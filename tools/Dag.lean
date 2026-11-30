import Lean
import Proofs.Basic
import Proofs.Cantor
import Proofs.Irrational
import Proofs.FTA
import Proofs.Euclid
import Proofs.Congruence
import Proofs.ListExtra
import Proofs.Fermat
import Proofs.PrimesOneMod4
import Proofs.PrimesOneMod3

open Lean

/-!
  tools/Dag.lean

  从 Lean 环境（Environment）中自动提取本项目中带证明的引理/定理之间的
  直接依赖关系，输出 lemma DAG（JSON / Mermaid / DOT）。

  依赖关系直接从已编译证明项的表达式树中收集常量名得到，而不是靠人工标注。
-/

namespace DagTool

/-- 手动登记的公开声明（DAG 的节点集合）。 -/
def roots : List Name := [
  -- Basic.lean
  ``Proofs.Prime,
  ``Proofs.Prime.two_le,
  ``Proofs.Prime.pos,
  ``Proofs.Prime.ne_zero,
  ``Proofs.Prime.ne_one,
  ``Proofs.prime_two,
  ``Proofs.dvd_mul_of_dvd_left,
  ``Proofs.dvd_mul_of_dvd_right,
  ``Proofs.mul_eq_div_mul_add_mod,
  ``Proofs.two_le_of_ne_zero_ne_one,
  ``Proofs.prime_dvd_mul,
  ``Proofs.prime_dvd_of_dvd_mul_self,
  ``Proofs.exists_prime_dvd,
  ``Proofs.fact,
  ``Proofs.fact_pos,
  ``Proofs.one_le_fact,
  ``Proofs.dvd_fact,
  ``Proofs.dvd_prod_of_mem,
  ``Proofs.prod_one_le,
  ``Proofs.prod_mod_four_one,
  ``Proofs.exists_prime_factorization,
  -- Cantor.lean
  ``Proofs.not_iff_not_self,
  ``Proofs.cantor_no_surjective,
  ``Proofs.cantor_no_surjective_exists,
  ``Proofs.nat_powerset_uncountable,
  -- Irrational.lean
  ``Proofs.mul_self_mul_self,
  ``Proofs.irrational_sqrt_prime,
  ``Proofs.irrational_sqrt_two,
  -- FTA.lean
  ``Proofs.prod_erase_of_mem,
  ``Proofs.prime_dvd_prod_imp_mem,
  ``Proofs.perm_cons_erase,
  ``Proofs.prod_nonempty_prime_ge_two,
  ``Proofs.prime_factorization_perm,
  ``Proofs.prime_factorization_unique_counts,
  -- Euclid.lean
  ``Proofs.infinitely_many_primes,
  ``Proofs.infinitely_many_primes_three_mod_four,
  -- Congruence.lean
  ``Proofs.ModEq,
  ``Proofs.modEq_refl,
  ``Proofs.modEq_symm,
  ``Proofs.modEq_trans,
  ``Proofs.modEq_mod,
  ``Proofs.modEq_zero_iff_dvd,
  ``Proofs.modEq_of_dvd,
  ``Proofs.dvd_of_modEq,
  ``Proofs.modEq_add,
  ``Proofs.modEq_mul,
  ``Proofs.modEq_pow,
  ``Proofs.modEq_prod_map,
  ``Proofs.modEq_lt,
  ``Proofs.modEq_cancel_add_right,
  ``Proofs.modEq_sub,
  -- ListExtra.lean
  ``Proofs.perm_prod_eq,
  ``Proofs.nodup_map,
  ``Proofs.perm_of_nodup,
  ``Proofs.prod_map_mul,
  ``Proofs.nodup_map_succ_range,
  ``Proofs.mem_map_succ_range,
  ``Proofs.length_map_succ_range,
  -- Fermat.lean
  ``Proofs.prime_dvd_prod_imp_dvd_mem,
  ``Proofs.prime_not_dvd_prod_range_succ,
  ``Proofs.pow_pred_modEq_one,
  ``Proofs.prime_dvd_pow_sub_self,
  -- PrimesOneMod4.lean / PrimesOneMod3.lean
  ``Proofs.infinitely_many_primes_one_mod_four,
  ``Proofs.infinitely_many_primes_one_mod_three
]

def isRoot (n : Name) : Bool := roots.contains n

/-- 收集表达式树中出现过的所有常量名。 -/
partial def collect (e : Expr) (acc : List Name) : List Name :=
  match e with
  | .const n _ => if acc.contains n then acc else n :: acc
  | .app f a => collect a (collect f acc)
  | .lam _ t b _ => collect b (collect t acc)
  | .forallE _ t b _ => collect b (collect t acc)
  | .letE _ t v b _ => collect b (collect v (collect t acc))
  | .mdata _ e => collect e acc
  | .proj _ _ e => collect e acc
  | _ => acc

def getValue (ci : ConstantInfo) : Option Expr :=
  match ci with
  | .defnInfo v => some v.value
  | .thmInfo v => some v.value
  | _ => none

/-- 某个声明在证明项中直接引用到的其它公开声明。 -/
def directDeps (env : Environment) (n : Name) : List Name :=
  match env.find? n with
  | none => []
  | some ci =>
    match getValue ci with
    | none => []
    | some e =>
      (collect e []).filter (fun x => x != n && isRoot x)

/-- 声明的种类。 -/
def kindOf (env : Environment) (n : Name) : String :=
  match env.find? n with
  | none => "unknown"
  | some ci =>
    match ci with
    | .defnInfo _ => "def"
    | .thmInfo _ => "theorem"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "ctor"
    | .recInfo _ => "rec"
    | .axiomInfo _ => "axiom"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quot"

def escape (s : String) : String :=
  s.replace "\\" "\\\\" |>.replace "\"" "\\\""

def jsonOf (env : Environment) (edges : List (Name × List Name)) : String :=
  let nodesJson := String.intercalate ",\n" <|
    roots.map (fun n =>
      "    {\"id\": \"" ++ escape n.toString ++ "\", \"kind\": \"" ++ kindOf env n ++ "\"}")
  let edgesJson := String.intercalate ",\n" <|
    edges.flatMap (fun (src, tos) =>
      tos.map (fun to =>
        "    {\"from\": \"" ++ escape src.toString ++ "\", \"to\": \"" ++ escape to.toString ++ "\"}"))
  "{\n  \"nodes\": [\n" ++ nodesJson ++ "\n  ],\n  \"edges\": [\n" ++ edgesJson ++ "\n  ]\n}\n"

def mermaidOf (edges : List (Name × List Name)) : String :=
  let idx : List (Name × Nat) := roots.mapIdx (fun i n => (n, i))
  let idOf (n : Name) : String :=
    match idx.find? (fun (m, _) => m == n) with
    | some (_, i) => "n" ++ toString i
    | none => "unknown"
  let header := "graph TD\n"
  let nodes := String.intercalate "\n" <|
    roots.map (fun n => "  " ++ idOf n ++ "[\"" ++ escape n.toString ++ "\"]")
  let es := String.intercalate "\n" <|
    edges.flatMap (fun (src, tos) => tos.map (fun to => "  " ++ idOf src ++ " --> " ++ idOf to))
  header ++ nodes ++ "\n" ++ es ++ "\n"

def dotOf (edges : List (Name × List Name)) : String :=
  let nodes := String.intercalate "\n" <|
    roots.map (fun n => "  \"" ++ escape n.toString ++ "\";")
  let es := String.intercalate "\n" <|
    edges.flatMap (fun (src, tos) => tos.map (fun to =>
      "  \"" ++ escape src.toString ++ "\" -> \"" ++ escape to.toString ++ "\";"))
  "digraph lemma_dag {\n  rankdir=LR;\n  node [shape=box, fontsize=10];\n" ++ nodes ++ "\n" ++ es ++ "\n}\n"

end DagTool

run_cmd do
  let env ← getEnv
  let edges := DagTool.roots.map (fun n => (n, DagTool.directDeps env n))
  let totalEdges := edges.foldl (fun acc (_, ts) => acc + ts.length) 0
  IO.println s!"nodes = {DagTool.roots.length}, edges = {totalEdges}"
  for (n, ts) in edges do
    if ts.length > 0 then
      IO.println s!"  {n} -> {ts.map (·.toString)}"
  IO.FS.writeFile "artifacts/lemma_dag.json" (DagTool.jsonOf env edges)
  IO.FS.writeFile "artifacts/lemma_dag.mmd" (DagTool.mermaidOf edges)
  IO.FS.writeFile "artifacts/lemma_dag.dot" (DagTool.dotOf edges)
  IO.println "wrote artifacts/lemma_dag.{json,mmd,dot}"
