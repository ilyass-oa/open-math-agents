import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Repeated large prime divisors along a fixed arithmetic progression.

For each of the k+1 shifts, a prime square contributes at most N/p²+1
parameters. All primes exceeding k+1 are odd. Telescoping on the odd
integers gives a strict saving below 1/(2*(k+1)), uniform in the cutoff.
The incomplete residue blocks contribute at most (k+1)*(sqrt (M*N)+1).
Thus even the set admitting any repeated large prime has size below N/2
for all sufficiently large N.

Credit: @ilyass-oa. The single-congruence counting argument adapts the
accepted Erdős 396 residue counts cited below.
-/

namespace OMA.Erdos396ParitySieve

open Finset
open scoped BigOperators Classical

/-- Count a single affine congruence by its quotient blocks. This is the
quotient injection used in @drdedge's accepted reduction
Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R2.H2.R1, here on the interval [1,N]. -/
private theorem square_congruence_count (M N p i : ℕ) (hp : p.Prime)
    (hiM : i + 1 < M) (hip : i + 1 < p) :
    ((Icc 1 N).filter fun t => p ^ 2 ∣ t * M - 1 - i).card ≤ N / p ^ 2 + 1 := by
  let S := (Icc 1 N).filter fun t => p ^ 2 ∣ t * M - 1 - i
  have bounds {t : ℕ} (ht : t ∈ S) : i + 1 < t * M := by
    have ht1 := (mem_Icc.mp (mem_filter.mp ht).1).1
    exact hiM.trans_le (Nat.le_mul_of_pos_left M ht1)
  have congruence {t : ℕ} (ht : t ∈ S) : M * t ≡ i + 1 [MOD p ^ 2] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' (show i+1 ≤ M*t by simpa [Nat.mul_comm] using (bounds ht).le)).mpr
    simpa only [Nat.sub_sub, Nat.add_comm 1 i, Nat.mul_comm M t] using (mem_filter.mp ht).2
  by_cases hpM : p ∣ M
  · have empty : S = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht
      have hit : p ∣ t*M - 1 - i := (show p ∣ p^2 from ⟨p, by ring⟩).trans (mem_filter.mp ht).2
      have hdiff := Nat.dvd_sub (dvd_mul_of_dvd_right hpM t) hit
      have hb := bounds ht
      rw [show t*M - (t*M-1-i) = i+1 by omega] at hdiff
      exact (Nat.not_le_of_lt hip) (Nat.le_of_dvd (Nat.succ_pos i) hdiff)
    change S.card ≤ _
    simp [empty]
  · have hcop : (p ^ 2).Coprime M := (hp.coprime_iff_not_dvd.mpr hpM).pow_left _
    change S.card ≤ _
    rw [← card_range (N / p ^ 2 + 1)]
    apply card_le_card_of_injOn (fun t => t / p ^ 2)
    · intro t ht
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp ht).1).2))
    · intro t ht u hu heq
      have he : t % p ^ 2 = u % p ^ 2 :=
        ((congruence ht).trans (congruence hu).symm).cancel_left_of_coprime hcop
      change t / p ^ 2 = u / p ^ 2 at heq
      have ht' := Nat.mod_add_div t (p ^ 2)
      have hu' := Nat.mod_add_div u (p ^ 2)
      rw [he, heq] at ht'
      omega

theorem square_rows_bound (k M N : ℕ) (_hk : 1 ≤ k) (hM : k + 1 < M) (_hN : 1 ≤ N) :
    ((Icc 1 N).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ ∃ i ≤ k, p ^ 2 ∣ t * M - 1 - i)).card ≤
        (k + 1) * ∑ p ∈ (Ioc (k + 1) (Nat.sqrt (M * N))).filter Nat.Prime, (N / p ^ 2 + 1) := by
  let P := (Ioc (k + 1) (Nat.sqrt (M * N))).filter Nat.Prime
  let S (i p : ℕ) := (Icc 1 N).filter (fun t => p ^ 2 ∣ t * M - 1 - i)
  have cover : ((Icc 1 N).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ ∃ i ≤ k, p ^ 2 ∣ t * M - 1 - i)) ⊆
      (range (k + 1)).biUnion (fun i => P.biUnion (S i)) := by
    intro t ht
    obtain ⟨htN, p, hp, hkp, i, hik, hdiv⟩ := mem_filter.mp ht
    obtain ⟨ht1, htmax⟩ := mem_Icc.mp htN
    have hMt : M ≤ t * M := Nat.le_mul_of_pos_left M ht1
    have hp2 : p ^ 2 ≤ M * N := calc
      p ^ 2 ≤ t * M - 1 - i := Nat.le_of_dvd (by omega) hdiv
      _ ≤ N * M := (show t * M - 1 - i ≤ t * M by omega).trans (Nat.mul_le_mul_right M htmax)
      _ = M * N := Nat.mul_comm ..
    exact mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr
      ⟨p, mem_filter.mpr ⟨mem_Ioc.mpr ⟨hkp, Nat.le_sqrt'.mpr hp2⟩, hp⟩,
       mem_filter.mpr ⟨htN, hdiv⟩⟩⟩
  refine (card_le_card cover).trans (card_biUnion_le.trans ?_)
  calc
    ∑ i ∈ range (k + 1), (P.biUnion (S i)).card ≤
        ∑ _i ∈ range (k + 1), ∑ p ∈ P, (N / p ^ 2 + 1) := by
      refine sum_le_sum fun i hi => card_biUnion_le.trans (sum_le_sum fun p hp => ?_)
      obtain ⟨hpp, hprime⟩ := mem_filter.mp hp
      have hpmin := (mem_Ioc.mp hpp).1
      have hi' := mem_range.mp hi
      exact square_congruence_count M N p i hprime (by omega) (by omega)
    _ = _ := by rw [sum_const, card_range, smul_eq_mul]

private theorem odd_square_step {x : ℚ} (hx : 0 < x) :
    2 * (1 / (x + 1)^2) + 1 / (x + 2) < 1 / x := by
  have h1 : 0 < x + 1 := by linarith
  have h2 : 0 < x + 2 := by linarith
  field_simp
  nlinarith

private theorem odd_square_block (a : ℚ) (ha : 0 < a) (s : ℕ) :
    2 * (∑ j ∈ Finset.range s, 1 / (a + 2 * (j : ℚ) + 1)^2) +
      1 / (a + 2 * (s : ℚ)) ≤ 1 / a := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ]
    have hs : 0 < a + 2 * (s : ℚ) := by positivity
    have next := (odd_square_step hs).le
    rw [show a + 2 * ((s : ℚ) + 1) = a + 2 * (s : ℚ) + 2 by ring]
    linarith only [ih, next]

theorem odd_prime_square_sum_gap (B : ℕ) (hB : 2 ≤ B) :
    ∃ δ : ℚ, 0 < δ ∧ ∀ S : ℕ,
      2 * (B : ℚ) * (∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (1 : ℚ) / (p : ℚ)^2) ≤
        1 - δ := by
  let A := 2 * ((B + 1) / 2)
  have hBA : B ≤ A := by dsimp [A]; omega
  have hA : 0 < (A : ℚ) := by exact_mod_cast (by omega : 0 < A)
  let c : ℚ := 2 * (1 / ((A : ℚ) + 1)^2) + 1 / ((A : ℚ) + 2)
  have hBq : 0 < (B : ℚ) := by exact_mod_cast (by omega : 0 < B)
  have hbound : (B : ℚ) * c < 1 := calc
    (B : ℚ) * c < (B : ℚ) * (1 / (A : ℚ)) :=
      mul_lt_mul_of_pos_left (odd_square_step hA) hBq
    _ ≤ 1 := by simpa [div_eq_mul_inv] using (div_le_one hA).mpr (by exact_mod_cast hBA)
  refine ⟨1 - (B : ℚ) * c, by linarith, ?_⟩
  intro S
  let f := fun j : ℕ => A + 2*j + 1
  have hsub : (Finset.Ioc B S).filter Nat.Prime ⊆ (Finset.range (S + 1)).image f := by
    intro p hp
    obtain ⟨hBp, hpS⟩ := Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1
    obtain ⟨q, hq⟩ := (Finset.mem_filter.mp hp).2.odd_of_ne_two (by omega)
    refine Finset.mem_image.mpr ⟨q - (B+1)/2, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp [f, A]
    omega
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℚ) / (p : ℚ)^2) hsub
    (fun i _ _ => by positivity)
  rw [Finset.sum_image (by intro i hi j hj hij; dsimp [f] at hij; omega)] at hsum
  rw [Finset.sum_range_succ'] at hsum
  have hsign : 0 ≤ 1 / (((A : ℚ) + 2) + 2 * (S : ℚ)) := by positivity
  have htail := odd_square_block ((A : ℚ) + 2) (by positivity) S
  have hshift (j : ℕ) : ((f (j + 1) : ℕ) : ℚ) = (A : ℚ) + 2 + 2 * (j : ℚ) + 1 := by
    dsimp [f]; push_cast; ring
  have hzero : ((f 0 : ℕ) : ℚ) = (A : ℚ) + 1 := by simp [f]
  simp_rw [hshift, hzero] at hsum
  have hfinal : 2 * (∑ p ∈ (Finset.Ioc B S).filter Nat.Prime, (1 : ℚ) / (p : ℚ)^2) ≤ c := by
    dsimp [c]
    linarith only [hsum, htail, hsign]
  have hm := mul_le_mul_of_nonneg_left hfinal hBq.le
  linarith only [hm]


/-- For fixed coefficients the incomplete residue blocks contribute sublinear error. -/
private lemma sqrt_error (c M : ℕ) :
    ∃ L : ℕ, ∀ N ≥ L, c * (Nat.sqrt (M*N) + 1) < N := by
  refine ⟨max ((2*c)^2*M) (2*c) + 1, ?_⟩
  intro N hN
  have hlarge : (2*c)^2*M < N := by omega
  have hconst : 2*c < N := by omega
  have hNpos : 0 < N := by omega
  have hsq : (2*c*Nat.sqrt (M*N))^2 < N^2 := calc
    _ = (2*c)^2 * (Nat.sqrt (M*N))^2 := mul_pow _ _ _
    _ ≤ (2*c)^2 * (M*N) := Nat.mul_le_mul_left _ (Nat.sqrt_le' _)
    _ = ((2*c)^2*M)*N := (Nat.mul_assoc ..).symm
    _ < N^2 := by simpa only [pow_two] using Nat.mul_lt_mul_of_pos_right hlarge hNpos
  have hlinear : 2*c*Nat.sqrt (M*N) < N := by
    by_contra! h
    exact (not_le_of_gt hsq) (Nat.pow_le_pow_left h 2)
  rw [Nat.mul_add, Nat.mul_one]
  rw [Nat.mul_assoc] at hlinear
  omega

private lemma prime_sum_floor (B S N : ℕ) :
    let P := (Ioc B S).filter Nat.Prime
    ((∑ p ∈ P, (N / p^2 + 1) : ℕ) : ℚ) ≤
      (N : ℚ) * (∑ p ∈ P, (1 : ℚ) / (p : ℚ)^2) + (S+1 : ℕ) := by
  intro P
  have hcard : P.card ≤ S+1 := by
    apply (card_le_card (t := range (S+1)) ?_).trans (card_range _).le
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp hp).1).2)
  have hfloor (p : ℕ) :
      ((N / p^2 : ℕ) : ℚ) ≤ (N : ℚ) * (1 / (p : ℚ)^2) := by
    calc
      _ ≤ (N : ℚ) / ((p^2 : ℕ) : ℚ) := Nat.cast_div_le
      _ = _ := by push_cast; ring
  push_cast
  rw [Finset.mul_sum, Finset.sum_add_distrib]
  have hcardQ : (P.card : ℚ) ≤ (S:ℚ)+1 := by exact_mod_cast hcard
  exact add_le_add (Finset.sum_le_sum fun p _ => hfloor p) (by simpa using hcardQ)

/-- A fixed strict saving in the reciprocal-square sum absorbs the incomplete blocks. -/
lemma eventually_below_half (B M : ℕ) (δ : ℚ) (hδ : 0 < δ)
    (gap : ∀ S : ℕ, 2 * (B : ℚ) *
      (∑ p ∈ (Ioc B S).filter Nat.Prime, (1 : ℚ) / (p : ℚ)^2) ≤ 1 - δ) :
    ∃ L : ℕ, ∀ N ≥ L, 2 * (B *
      ∑ p ∈ (Ioc B (Nat.sqrt (M*N))).filter Nat.Prime, (N / p^2 + 1)) < N := by
  obtain ⟨c, hc⟩ := exists_nat_gt (2*(B:ℚ)/δ)
  have hcoef : 2*(B:ℚ) ≤ (c:ℚ)*δ := ((div_lt_iff₀ hδ).mp hc).le
  obtain ⟨L, cut⟩ := sqrt_error c M
  refine ⟨L, fun N hN => ?_⟩
  let S := Nat.sqrt (M*N)
  let P := (Ioc B S).filter Nat.Prime
  let mass := ∑ p ∈ P, (1:ℚ) / (p:ℚ)^2
  let total := ∑ p ∈ P, (N / p^2 + 1)
  have htotal : (total:ℚ) ≤ (N:ℚ)*mass + ((S+1 : ℕ):ℚ) := prime_sum_floor B S N
  have hmain : (N:ℚ)*(2*(B:ℚ)*mass) ≤ (N:ℚ)*(1-δ) :=
    mul_le_mul_of_nonneg_left (gap S) (Nat.cast_nonneg _)
  have hN' : (c:ℚ) * ((S+1 : ℕ):ℚ) < (N:ℚ) := by exact_mod_cast cut N hN
  have herror : (2*(B:ℚ)) * ((S+1 : ℕ):ℚ) < (N:ℚ)*δ := calc
    _ ≤ ((c:ℚ)*δ)*((S+1 : ℕ):ℚ) := mul_le_mul_of_nonneg_right hcoef (Nat.cast_nonneg _)
    _ = ((c:ℚ)*((S+1 : ℕ):ℚ))*δ := by ring
    _ < _ := mul_lt_mul_of_pos_right hN' hδ
  have hfull : (2:ℚ)*((B:ℚ)*(total:ℚ)) < (N:ℚ) := calc
    _ ≤ (2*(B:ℚ))*((N:ℚ)*mass + ((S+1 : ℕ):ℚ)) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left htotal (by positivity)
    _ = (N:ℚ)*(2*(B:ℚ)*mass) + (2*(B:ℚ))*((S+1 : ℕ):ℚ) := by ring
    _ < (N:ℚ)*(1-δ) + (N:ℚ)*δ := add_lt_add_of_le_of_lt hmain herror
    _ = _ := by ring
  exact_mod_cast hfull


/-- The eventual strict half-bound already holds for every repeated large
prime in the window, irrespective of the number of carries. -/
theorem square_hits_below_half (k M : ℕ) (hk : 1 ≤ k) (hM : k+1 < M) :
    ∃ L : ℕ, ∀ N ≥ L, 2 * ((Icc 1 N).filter (fun t =>
      ∃ p : ℕ, p.Prime ∧ k+1 < p ∧ ∃ i ≤ k, p^2 ∣ t*M-1-i)).card < N := by
  classical
  obtain ⟨δ, hδ, gap⟩ := odd_prime_square_sum_gap (k+1) (by omega)
  obtain ⟨L, bound⟩ := eventually_below_half (k+1) M δ hδ gap
  refine ⟨max L 1, fun N hN => ?_⟩
  exact (Nat.mul_le_mul_left 2 (square_rows_bound k M N hk hM ((le_max_right ..).trans hN))).trans_lt
    (bound N ((le_max_left ..).trans hN))

end OMA.Erdos396ParitySieve

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro k M hk hM forced
  have hkM : k + 1 < M :=
    Nat.lt_two_pow_self.trans_le
      (Nat.le_of_dvd hM (forced 2 Nat.prime_two (by omega)))
  obtain ⟨L, bound⟩ := OMA.Erdos396ParitySieve.square_hits_below_half k M hk hkM
  refine ⟨L, fun N hN => lt_of_le_of_lt (Nat.mul_le_mul_left 2 (Finset.card_le_card ?_)) (bound N hN)⟩
  intro t ht
  obtain ⟨ht, p, hp, hkp, i, hi, hv, _⟩ := Finset.mem_filter.mp ht
  refine Finset.mem_filter.mpr ⟨ht, p, hp, hkp, i, hi, ?_⟩
  have hterm : t * M - 1 - i ≠ 0 := fun e => by simp [e] at hv
  exact (hp.pow_dvd_iff_le_factorization hterm).mpr hv
