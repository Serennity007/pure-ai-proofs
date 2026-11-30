import Proofs.Basic
import Proofs.Cantor
import Proofs.Irrational
import Proofs.FTA
import Proofs.Euclid

open Proofs

-- Basic.lean
#print axioms Proofs.prime_two
#print axioms Proofs.prime_dvd_mul
#print axioms Proofs.prime_dvd_of_dvd_mul_self
#print axioms Proofs.exists_prime_dvd
#print axioms Proofs.fact_pos
#print axioms Proofs.dvd_fact
#print axioms Proofs.dvd_prod_of_mem
#print axioms Proofs.prod_one_le
#print axioms Proofs.prod_mod_four_one
#print axioms Proofs.exists_prime_factorization
-- Cantor.lean
#print axioms Proofs.not_iff_not_self
#print axioms Proofs.cantor_no_surjective
#print axioms Proofs.cantor_no_surjective_exists
#print axioms Proofs.nat_powerset_uncountable
-- Irrational.lean
#print axioms Proofs.mul_self_mul_self
#print axioms Proofs.irrational_sqrt_prime
#print axioms Proofs.irrational_sqrt_two
-- FTA.lean
#print axioms Proofs.prod_erase_of_mem
#print axioms Proofs.prime_dvd_prod_imp_mem
#print axioms Proofs.perm_cons_erase
#print axioms Proofs.prod_nonempty_prime_ge_two
#print axioms Proofs.prime_factorization_perm
#print axioms Proofs.prime_factorization_unique_counts

-- Euclid.lean
#print axioms Proofs.infinitely_many_primes
#print axioms Proofs.infinitely_many_primes_three_mod_four
