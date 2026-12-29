/-
solver: "@xiaoxiaoxiaotao"
harness: "antigravity, devin"
model: "gemini-4-neon, swe-2.1-max"
reasoning_effort: "max"
-/
import Mathlib

open scoped BigOperators Polynomial

namespace TwoCoordFoldingDisproof

/-- Alternating signs at `0, 1, ..., n` give a root in each unit interval `(m, m+1)`. -/
private lemma exists_root_in_unit_Ioo {f : ℝ[X]} {n : ℕ}
    (hsign : ∀ t : ℕ, t ≤ n → 0 < (-1 : ℝ) ^ t * f.eval (t : ℝ))
    {m : ℕ} (hm : m < n) :
    ∃ r ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1), f.eval r = 0 := by
  have h1 := hsign m (le_of_lt hm)
  have h2 := hsign (m + 1) hm
  have hcont : ContinuousOn (fun x => f.eval x) (Set.Icc (m : ℝ) ((m : ℝ) + 1)) :=
    f.continuous.continuousOn
  have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
  by_cases heven : Even m
  · have hpos : 0 < f.eval (m : ℝ) := by
      simpa [heven.neg_one_pow] using h1
    have hneg : f.eval ((m : ℝ) + 1) < 0 := by
      have hodd : Odd (m + 1) := heven.add_one
      have := h2
      rw [hodd.neg_one_pow] at this
      push_cast at this
      linarith
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo' hle hcont ⟨hneg, hpos⟩
    exact ⟨r, hr, hfr⟩
  · have hodd : Odd m := Nat.not_even_iff_odd.mp heven
    have hneg : f.eval (m : ℝ) < 0 := by
      have := h1
      rw [hodd.neg_one_pow] at this
      linarith
    have hpos : 0 < f.eval ((m : ℝ) + 1) := by
      have hev : Even (m + 1) := hodd.add_one
      have := h2
      rw [hev.neg_one_pow] at this
      push_cast at this
      linarith
    obtain ⟨r, hr, hfr⟩ := intermediate_value_Ioo hle hcont ⟨hneg, hpos⟩
    exact ⟨r, hr, hfr⟩

/-- Degree bound for substituting two polynomials of degree `≤ d₀` into a homogeneous polynomial of degree `k`. -/
private lemma natDegree_aeval_le {P₁ P₂ : ℝ[X]} {d₀ : ℕ}
    (hP₁ : P₁.natDegree ≤ d₀) (hP₂ : P₂.natDegree ≤ d₀)
    {k : ℕ} {G : MvPolynomial (Fin 2) ℝ} (hG : G.IsHomogeneous k) :
    (MvPolynomial.aeval (fun i => ![P₁, P₂] i) G).natDegree ≤ d₀ * k := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun d hd => ?_
  have hd_deg : d 0 + d 1 = k := by
    have h := hG (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  have hprod : (∏ i : Fin 2, (![P₁, P₂] i) ^ d i) = P₁ ^ d 0 * P₂ ^ d 1 := by
    simp [Fin.prod_univ_two]
  rw [hprod]
  calc (Polynomial.C (G.coeff d) * (P₁ ^ d 0 * P₂ ^ d 1)).natDegree
      ≤ (Polynomial.C (G.coeff d)).natDegree + (P₁ ^ d 0 * P₂ ^ d 1).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ 0 + ((P₁ ^ d 0).natDegree + (P₂ ^ d 1).natDegree) := by
        simp only [Polynomial.natDegree_C]
        exact Nat.add_le_add_left Polynomial.natDegree_mul_le _
    _ ≤ d 0 * P₁.natDegree + d 1 * P₂.natDegree := by
        simp only [zero_add]
        exact Nat.add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
    _ ≤ d 0 * d₀ + d 1 * d₀ := by
        exact Nat.add_le_add (Nat.mul_le_mul_left _ hP₁) (Nat.mul_le_mul_left _ hP₂)
    _ = d₀ * k := by rw [← Nat.add_mul, hd_deg, mul_comm]

/-- Homogeneity identity: `G(x, y) = y^k * G(x/y, 1)` for `y ≠ 0`. -/
private lemma homogeneous_eval_eq_pow_mul {k : ℕ} {G : MvPolynomial (Fin 2) ℝ}
    (hG : G.IsHomogeneous k) (x y : ℝ) (hy : y ≠ 0) :
    MvPolynomial.eval ![x, y] G =
      y ^ k * (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] G).eval (x / y) := by
  classical
  have h1 : (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] G).eval (x / y) =
      MvPolynomial.eval ![x / y, 1] G := by
    rw [MvPolynomial.eval_eq', MvPolynomial.eval₂_eq', ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp [Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_pow]
  rw [h1, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_deg : d 0 + d 1 = k := by
    have h := hG (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one]
  rw [div_pow]
  have hy0 : y ^ d 0 ≠ 0 := pow_ne_zero _ hy
  calc G.coeff d * (x ^ d 0 * y ^ d 1)
      = y ^ (d 0 + d 1) * (G.coeff d * (x ^ d 0 / y ^ d 0)) := by
        rw [pow_add]
        field_simp [hy0]
    _ = y ^ k * (G.coeff d * (x ^ d 0 / y ^ d 0)) := by rw [hd_deg]

/-- Linear substitution preserves homogeneity of degree `k`. -/
private lemma isHomogeneous_linear_subst {k : ℕ} {G : MvPolynomial (Fin 2) ℝ}
    (hG : G.IsHomogeneous k) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) :
    (MvPolynomial.aeval
      (![MvPolynomial.C a₁₁ * MvPolynomial.X 0 + MvPolynomial.C a₁₂ * MvPolynomial.X 1,
         MvPolynomial.C a₂₁ * MvPolynomial.X 0 + MvPolynomial.C a₂₂ * MvPolynomial.X 1] :
        Fin 2 → MvPolynomial (Fin 2) ℝ) G).IsHomogeneous k := by
  classical
  set L₀ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a₁₁ * MvPolynomial.X 0 + MvPolynomial.C a₁₂ * MvPolynomial.X 1
  set L₁ : MvPolynomial (Fin 2) ℝ :=
    MvPolynomial.C a₂₁ * MvPolynomial.X 0 + MvPolynomial.C a₂₂ * MvPolynomial.X 1
  have hL₀ : L₀.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).C_mul a₁₁).add
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).C_mul a₁₂)
  have hL₁ : L₁.IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X ℝ (0 : Fin 2)).C_mul a₂₁).add
      ((MvPolynomial.isHomogeneous_X ℝ (1 : Fin 2)).C_mul a₂₂)
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun d hd => ?_
  have hd_deg : d 0 + d 1 = k := by
    have h := hG (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h
  have hprod : (∏ i : Fin 2, (![L₀, L₁] i) ^ d i) = L₀ ^ d 0 * L₁ ^ d 1 := by
    simp [Fin.prod_univ_two]
  rw [hprod]
  have hpow : (L₀ ^ d 0 * L₁ ^ d 1).IsHomogeneous (d 0 + d 1) := by
    simpa [one_mul] using (hL₀.pow (d 0)).mul (hL₁.pow (d 1))
  rw [hd_deg] at hpow
  exact hpow.C_mul (G.coeff d)

/-- Degree of `G(X, 1)` is at most `k` when `G` is homogeneous of degree `k`. -/
private lemma natDegree_evalX1_le {k : ℕ} {G : MvPolynomial (Fin 2) ℝ}
    (hG : G.IsHomogeneous k) :
    (MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, 1] G).natDegree ≤ k := by
  have h1 : (Polynomial.X : ℝ[X]).natDegree ≤ (1 : ℕ) := by simp
  have h2 : (1 : ℝ[X]).natDegree ≤ (1 : ℕ) := by simp
  simpa [one_mul, MvPolynomial.aeval_def] using natDegree_aeval_le h1 h2 hG

/-- Evaluation of `aeval ![P₁, P₂] G` at `t` equals `eval ![P₁.eval t, P₂.eval t] G`. -/
private lemma eval_aeval_eq {P₁ P₂ : ℝ[X]} (G : MvPolynomial (Fin 2) ℝ) (t : ℝ) :
    (MvPolynomial.aeval (fun i => ![P₁, P₂] i) G).eval t =
      MvPolynomial.eval ![P₁.eval t, P₂.eval t] G := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', MvPolynomial.eval_eq',
    ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [Fin.prod_univ_two, Polynomial.eval_mul, Polynomial.eval_pow]

/-- Unit-interval root density: lower and upper bounds on `#(roots of f in (a, b))`. -/
private lemma root_density_bounds {f : ℝ[X]} {D : ℕ} (hf0 : f ≠ 0)
    (hdeg : f.natDegree ≤ 3 * D)
    (hsign : ∀ t : ℕ, t ≤ 3 * D - 1 → 0 < (-1 : ℝ) ^ t * f.eval (t : ℝ))
    {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbD : b ≤ (3 * D - 1 : ℕ)) :
    b - a - 2 ≤ ((f.roots.toFinset.filter (fun r => a < r ∧ r < b)).card : ℝ) ∧
    ((f.roots.toFinset.filter (fun r => a < r ∧ r < b)).card : ℝ) ≤ b - a + 4 := by
  classical
  set S := f.roots.toFinset.filter (fun r => a < r ∧ r < b)
  have hρ_ex : ∀ m : ℕ, m < 3 * D - 1 → ∃ r ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1), f.eval r = 0 :=
    fun m hm => exists_root_in_unit_Ioo hsign hm
  choose ρ hρ_mem hρ_root using hρ_ex
  have hρ_inj : ∀ {m₁ m₂ : ℕ} (h1 : m₁ < 3 * D - 1) (h2 : m₂ < 3 * D - 1),
      ρ m₁ h1 = ρ m₂ h2 → m₁ = m₂ := by
    intro m₁ m₂ h1 h2 heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1u := (hρ_mem m₁ h1).2
      have h2l := (hρ_mem m₂ h2).1
      have : ((m₁ : ℝ) + 1) ≤ (m₂ : ℝ) := by exact_mod_cast hlt
      linarith
    · have h2u := (hρ_mem m₂ h2).2
      have h1l := (hρ_mem m₁ h1).1
      have : ((m₂ : ℝ) + 1) ≤ (m₁ : ℝ) := by exact_mod_cast hlt
      linarith
  constructor
  · -- Lower bound: map Ico ⌈a⌉₊ (⌊b⌋₊) into S
    by_cases hsmall : b - a ≤ 2
    · have : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
      linarith
    · push Not at hsmall
      set lo := ⌈a⌉₊
      set hi := ⌊b⌋₊
      have hlo_ge : a ≤ (lo : ℝ) := Nat.le_ceil a
      have hlo_lt : (lo : ℝ) < a + 1 := Nat.ceil_lt_add_one ha0
      have hhi_le : (hi : ℝ) ≤ b := Nat.floor_le (le_trans ha0 hab)
      have hhi_gt : b - 1 < (hi : ℝ) := by linarith [Nat.lt_floor_add_one b]
      have hlo_le_hi : lo ≤ hi := by
        have : (lo : ℝ) < (hi : ℝ) + 1 := by linarith
        exact_mod_cast Nat.le_of_lt_succ (by exact_mod_cast this)
      have hhi_le_n : hi ≤ 3 * D - 1 := by
        exact_mod_cast le_trans hhi_le hbD
      let T := Finset.Ico lo hi
      have hsub : T.attach.image (fun x => ρ x.1 (lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hhi_le_n)) ⊆ S := by
        intro r hr
        rcases Finset.mem_image.mp hr with ⟨⟨m, hm⟩, _, rfl⟩
        have hm' := Finset.mem_Ico.mp hm
        have hlt_n := lt_of_lt_of_le hm'.2 hhi_le_n
        have hmem := hρ_mem m hlt_n
        have hrt := hρ_root m hlt_n
        rw [Finset.mem_filter, Multiset.mem_toFinset, Polynomial.mem_roots hf0]
        refine ⟨hrt, ?_, ?_⟩
        · have : (lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm'.1
          linarith [hmem.1]
        · have : (m : ℝ) + 1 ≤ (hi : ℝ) := by exact_mod_cast hm'.2
          linarith [hmem.2]
      have hinj_T : Set.InjOn (fun x : {x // x ∈ T} => ρ x.1 (lt_of_lt_of_le (Finset.mem_Ico.mp x.2).2 hhi_le_n))
          (T.attach : Set {x // x ∈ T}) := by
        intro x _ y _ heq
        exact Subtype.ext (hρ_inj _ _ heq)
      have hcard : T.card ≤ S.card := by
        calc T.card = T.attach.card := (Finset.card_attach).symm
          _ = (T.attach.image _).card := (Finset.card_image_of_injOn hinj_T).symm
          _ ≤ S.card := Finset.card_le_card hsub
      have hT : T.card = hi - lo := Nat.card_Ico lo hi
      have hcast : ((hi - lo : ℕ) : ℝ) ≤ (S.card : ℝ) := by
        rw [← hT]; exact_mod_cast hcard
      rw [Nat.cast_sub hlo_le_hi] at hcast
      linarith
  · -- Upper bound: roots outside S come from m < ⌊a⌋₊ and m ≥ ⌈b⌉₊
    set lo := ⌊a⌋₊
    set hi := ⌈b⌉₊
    have hlo_le : (lo : ℝ) ≤ a := Nat.floor_le ha0
    have hlo_gt : a - 1 < (lo : ℝ) := by linarith [Nat.lt_floor_add_one a]
    have hhi_ge : b ≤ (hi : ℝ) := Nat.le_ceil b
    have hhi_lt : (hi : ℝ) < b + 1 := Nat.ceil_lt_add_one (le_trans ha0 hab)
    let U := (Finset.range (3 * D - 1)).filter (fun m => m < lo ∨ hi ≤ m)
    have hsub : U.attach.image (fun x => ρ x.1 (Finset.mem_range.mp (Finset.mem_filter.mp x.2).1)) ⊆
        f.roots.toFinset \ S := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨⟨m, hm⟩, _, rfl⟩
      have hm' := Finset.mem_filter.mp hm
      have hlt_n := Finset.mem_range.mp hm'.1
      have hmem := hρ_mem m hlt_n
      have hrt := hρ_root m hlt_n
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf0).mpr hrt)
      · intro hmemS
        have ⟨_, ha_lt, hb_lt⟩ := Finset.mem_filter.mp hmemS
        rcases hm'.2 with hlt | hge
        · have : (m : ℝ) + 1 ≤ (lo : ℝ) := by exact_mod_cast hlt
          linarith [hmem.2]
        · have : (hi : ℝ) ≤ (m : ℝ) := by exact_mod_cast hge
          linarith [hmem.1]
    have hinj_U : Set.InjOn (fun x : {x // x ∈ U} => ρ x.1 (Finset.mem_range.mp (Finset.mem_filter.mp x.2).1))
        (U.attach : Set {x // x ∈ U}) := by
      intro x _ y _ heq
      exact Subtype.ext (hρ_inj _ _ heq)
    have hU_le : U.card ≤ (f.roots.toFinset \ S).card := by
      calc U.card = U.attach.card := (Finset.card_attach).symm
        _ = (U.attach.image _).card := (Finset.card_image_of_injOn hinj_U).symm
        _ ≤ (f.roots.toFinset \ S).card := Finset.card_le_card hsub
    have hcomp : ((Finset.range (3 * D - 1)).filter (fun m => ¬ (m < lo ∨ hi ≤ m))) ⊆ Finset.Ico lo hi := by
      intro m hm
      have hm' := (Finset.mem_filter.mp hm).2
      rw [Finset.mem_Ico]
      omega
    have hcomp_card : ((Finset.range (3 * D - 1)).filter (fun m => ¬ (m < lo ∨ hi ≤ m))).card ≤ hi - lo := by
      calc _ ≤ (Finset.Ico lo hi).card := Finset.card_le_card hcomp
        _ = hi - lo := Nat.card_Ico lo hi
    have hpart := Finset.card_filter_add_card_filter_not (s := Finset.range (3 * D - 1))
      (p := fun m => m < lo ∨ hi ≤ m)
    rw [Finset.card_range] at hpart
    have htot : f.roots.toFinset.card ≤ 3 * D :=
      le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' f) hdeg)
    have hS_sub : S ⊆ f.roots.toFinset := Finset.filter_subset _ _
    have hsum : (f.roots.toFinset \ S).card + S.card = f.roots.toFinset.card :=
      Finset.card_sdiff_add_card_eq_card hS_sub
    have hlo_le_hi : lo ≤ hi := by
      have : (lo : ℝ) ≤ (hi : ℝ) := le_trans hlo_le (le_trans hab hhi_ge)
      exact_mod_cast this
    have hU_eq : U.card = ((Finset.range (3 * D - 1)).filter (fun m => m < lo ∨ hi ≤ m)).card := rfl
    have hS_nat : S.card ≤ (hi - lo) + 1 := by omega
    have hS_real : (S.card : ℝ) ≤ ((hi - lo : ℕ) : ℝ) + 1 := by exact_mod_cast hS_nat
    rw [Nat.cast_sub hlo_le_hi] at hS_real
    linarith

/-- Helper bound for the quadratic perturbation error in `e₂`. -/
private lemma abs_e2_err_le {D r' s' u' dr ds du : ℝ}
    (hD : 0 ≤ D)
    (hr' : |r'| ≤ 3 * D + 30) (hs' : |s'| ≤ 3 * D + 30) (hu' : |u'| ≤ 3 * D + 30)
    (hdr : |dr| ≤ 30) (hds : |ds| ≤ 30) (hdu : |du| ≤ 30) :
    |(r' + dr) * (s' + ds) + (s' + ds) * (u' + du) + (u' + du) * (r' + dr) -
      (r' * s' + s' * u' + u' * r')| ≤ 540 * D + 8100 := by
  have h1 : (r' + dr) * (s' + ds) + (s' + ds) * (u' + du) + (u' + du) * (r' + dr) -
      (r' * s' + s' * u' + u' * r') =
      dr * (s' + u') + ds * (r' + u') + du * (r' + s') + (dr * ds + ds * du + du * dr) := by ring
  rw [h1]
  have a1 : |dr * (s' + u')| ≤ 30 * (6 * D + 60) := by
    rw [abs_mul]
    have hsu : |s' + u'| ≤ 6 * D + 60 := by linarith only [abs_add_le s' u', hs', hu']
    exact mul_le_mul hdr hsu (abs_nonneg _) (by norm_num)
  have a2 : |ds * (r' + u')| ≤ 30 * (6 * D + 60) := by
    rw [abs_mul]
    have hru : |r' + u'| ≤ 6 * D + 60 := by linarith only [abs_add_le r' u', hr', hu']
    exact mul_le_mul hds hru (abs_nonneg _) (by norm_num)
  have a3 : |du * (r' + s')| ≤ 30 * (6 * D + 60) := by
    rw [abs_mul]
    have hrs : |r' + s'| ≤ 6 * D + 60 := by linarith only [abs_add_le r' s', hr', hs']
    exact mul_le_mul hdu hrs (abs_nonneg _) (by norm_num)
  have b1 : |dr * ds| ≤ 900 := by
    rw [abs_mul]; linarith only [mul_le_mul hdr hds (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 30)]
  have b2 : |ds * du| ≤ 900 := by
    rw [abs_mul]; linarith only [mul_le_mul hds hdu (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 30)]
  have b3 : |du * dr| ≤ 900 := by
    rw [abs_mul]; linarith only [mul_le_mul hdu hdr (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 30)]
  have t1 := abs_add_le (dr * (s' + u') + ds * (r' + u') + du * (r' + s')) (dr * ds + ds * du + du * dr)
  have t2 := abs_add_le (dr * (s' + u') + ds * (r' + u')) (du * (r' + s'))
  have t3 := abs_add_le (dr * (s' + u')) (ds * (r' + u'))
  have t4 := abs_add_le (dr * ds + ds * du) (du * dr)
  have t5 := abs_add_le (dr * ds) (ds * du)
  linarith only [a1, a2, a3, b1, b2, b3, t1, t2, t3, t4, t5, hD]

/-- Collinearity algebraic contradiction from three triples `(r_j, s_j, u_j)` at `j = 0, M, 2*M`. -/
private lemma vieta_collinearity_contradiction
    {D M : ℕ} (hD : D = 10000000000) (hM : 14000000 ≤ M)
    {r₀ rM r2 s₀ sM s2 u₀ uM u2 : ℝ}
    (hr₀ : 0 ≤ r₀ ∧ r₀ ≤ 3 * (D : ℝ)) (hrM : 0 ≤ rM ∧ rM ≤ 3 * (D : ℝ)) (hr2 : 0 ≤ r2 ∧ r2 ≤ 3 * (D : ℝ))
    (hs₀ : 0 ≤ s₀ ∧ s₀ ≤ 3 * (D : ℝ)) (hsM : 0 ≤ sM ∧ sM ≤ 3 * (D : ℝ)) (hs2 : 0 ≤ s2 ∧ s2 ≤ 3 * (D : ℝ))
    (hu₀ : 0 ≤ u₀ ∧ u₀ ≤ 3 * (D : ℝ)) (huM : 0 ≤ uM ∧ uM ≤ 3 * (D : ℝ)) (hu2 : 0 ≤ u2 ∧ u2 ≤ 3 * (D : ℝ))
    {ε₁ ε₂ ε₃ : ℝ} (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hε₃ : ε₃ = 1 ∨ ε₃ = -1)
    (hrm : |rM - (r₀ + ε₁ * (M : ℝ))| ≤ 30) (hr2m : |r2 - (r₀ + ε₁ * (2 * (M : ℝ)))| ≤ 30)
    (hsm : |sM - (s₀ + ε₂ * (M : ℝ))| ≤ 30) (hs2m : |s2 - (s₀ + ε₂ * (2 * (M : ℝ)))| ≤ 30)
    (hum : |uM - (u₀ + ε₃ * (M : ℝ))| ≤ 30) (hu2m : |u2 - (u₀ + ε₃ * (2 * (M : ℝ)))| ≤ 30)
    (A₁ B₁ A₂ B₂ l₀ lM l2 : ℝ)
    (he10 : r₀ + s₀ + u₀ = A₁ + B₁ * l₀)
    (he1M : rM + sM + uM = A₁ + B₁ * lM)
    (he12 : r2 + s2 + u2 = A₁ + B₁ * l2)
    (he20 : r₀ * s₀ + s₀ * u₀ + u₀ * r₀ = A₂ + B₂ * l₀)
    (he2M : rM * sM + sM * uM + uM * rM = A₂ + B₂ * lM)
    (he22 : r2 * s2 + s2 * u2 + u2 * r2 = A₂ + B₂ * l2) :
    False := by
  let e10 := r₀ + s₀ + u₀
  let e1M := rM + sM + uM
  let e12 := r2 + s2 + u2
  let e20 := r₀ * s₀ + s₀ * u₀ + u₀ * r₀
  let e2M := rM * sM + sM * uM + uM * rM
  let e22 := r2 * s2 + s2 * u2 + u2 * r2
  have hcol : (e12 - e10) * (2 * (e2M - e20) - (e22 - e20)) =
      (2 * (e1M - e10) - (e12 - e10)) * (e22 - e20) := by
    change (r2 + s2 + u2 - (r₀ + s₀ + u₀)) *
        (2 * (rM * sM + sM * uM + uM * rM - (r₀ * s₀ + s₀ * u₀ + u₀ * r₀)) -
          (r2 * s2 + s2 * u2 + u2 * r2 - (r₀ * s₀ + s₀ * u₀ + u₀ * r₀))) =
      (2 * (rM + sM + uM - (r₀ + s₀ + u₀)) - (r2 + s2 + u2 - (r₀ + s₀ + u₀))) *
        (r2 * s2 + s2 * u2 + u2 * r2 - (r₀ * s₀ + s₀ * u₀ + u₀ * r₀))
    rw [he10, he1M, he12, he20, he2M, he22]; ring
  have hσ₁ : 1 ≤ |ε₁ + ε₂ + ε₃| := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;> norm_num
  have hσ₂ : 1 ≤ |ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁| := by
    rcases hε₁ with rfl | rfl <;> rcases hε₂ with rfl | rfl <;> rcases hε₃ with rfl | rfl <;> norm_num
  have hMr : (14000000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hDr : (D : ℝ) = 10000000000 := by exact_mod_cast hD
  have hD0 : (0 : ℝ) ≤ (D : ℝ) := by linarith only [hDr]
  let δrM := rM - (r₀ + ε₁ * (M : ℝ))
  let δr2 := r2 - (r₀ + ε₁ * (2 * (M : ℝ)))
  let δsM := sM - (s₀ + ε₂ * (M : ℝ))
  let δs2 := s2 - (s₀ + ε₂ * (2 * (M : ℝ)))
  let δuM := uM - (u₀ + ε₃ * (M : ℝ))
  let δu2 := u2 - (u₀ + ε₃ * (2 * (M : ℝ)))
  have hδrM := abs_le.mp hrm
  have hδr2 := abs_le.mp hr2m
  have hδsM := abs_le.mp hsm
  have hδs2 := abs_le.mp hs2m
  have hδuM := abs_le.mp hum
  have hδu2 := abs_le.mp hu2m
  have he1_diff : e12 - e10 = 2 * (M : ℝ) * (ε₁ + ε₂ + ε₃) + (δr2 + δs2 + δu2) := by
    dsimp only [e12, e10, δr2, δs2, δu2]; ring
  have he1_sec : 2 * (e1M - e10) - (e12 - e10) = 2 * (δrM + δsM + δuM) - (δr2 + δs2 + δu2) := by
    dsimp only [e1M, e12, e10, δrM, δsM, δuM, δr2, δs2, δu2]; ring
  have he1_diff_lb : 2 * (M : ℝ) - 90 ≤ |e12 - e10| := by
    rw [he1_diff]
    have h1 : |2 * (M : ℝ) * (ε₁ + ε₂ + ε₃)| ≤
        |2 * (M : ℝ) * (ε₁ + ε₂ + ε₃) + (δr2 + δs2 + δu2)| + |δr2 + δs2 + δu2| := by
      calc |2 * (M : ℝ) * (ε₁ + ε₂ + ε₃)|
          = |(2 * (M : ℝ) * (ε₁ + ε₂ + ε₃) + (δr2 + δs2 + δu2)) + -(δr2 + δs2 + δu2)| := by ring_nf
        _ ≤ _ + |-(δr2 + δs2 + δu2)| := abs_add_le _ _
        _ = _ + |δr2 + δs2 + δu2| := by rw [abs_neg]
    have h2 : 2 * (M : ℝ) ≤ |2 * (M : ℝ) * (ε₁ + ε₂ + ε₃)| := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hMr] : (0 : ℝ) ≤ 2 * (M : ℝ))]
      nlinarith only [hσ₁, hMr]
    have h3 : |δr2 + δs2 + δu2| ≤ 90 := by
      rw [abs_le]; constructor <;> linarith only [hδr2.1, hδr2.2, hδs2.1, hδs2.2, hδu2.1, hδu2.2]
    linarith only [h1, h2, h3]
  have he1_sec_ub : |2 * (e1M - e10) - (e12 - e10)| ≤ 270 := by
    rw [he1_sec, abs_le]; constructor <;>
      linarith only [hδrM.1, hδrM.2, hδsM.1, hδsM.2, hδuM.1, hδuM.2, hδr2.1, hδr2.2, hδs2.1, hδs2.2, hδu2.1, hδu2.2]
  have hε1_abs : |ε₁| = 1 := by rcases hε₁ with rfl | rfl <;> norm_num
  have hε2_abs : |ε₂| = 1 := by rcases hε₂ with rfl | rfl <;> norm_num
  have hε3_abs : |ε₃| = 1 := by rcases hε₃ with rfl | rfl <;> norm_num
  have hpair_ub : ∀ {x₀ x₂ y₀ y₂ : ℝ},
      0 ≤ x₀ → x₀ ≤ 3 * (D : ℝ) → 0 ≤ x₂ → x₂ ≤ 3 * (D : ℝ) →
      0 ≤ y₀ → y₀ ≤ 3 * (D : ℝ) → 0 ≤ y₂ → y₂ ≤ 3 * (D : ℝ) →
      |x₂ - x₀| ≤ 2 * (M : ℝ) + 30 → |y₂ - y₀| ≤ 2 * (M : ℝ) + 30 →
      |x₂ * y₂ - x₀ * y₀| ≤ 6 * (D : ℝ) * (2 * (M : ℝ) + 30) := by
    intro x₀ x₂ y₀ y₂ hx₀l hx₀u _ _ _ _ hy₂l hy₂u hdx hdy
    have hsplit : x₂ * y₂ - x₀ * y₀ = (x₂ - x₀) * y₂ + x₀ * (y₂ - y₀) := by ring
    rw [hsplit]
    have h1 := abs_add_le ((x₂ - x₀) * y₂) (x₀ * (y₂ - y₀))
    rw [abs_mul, abs_mul, abs_of_nonneg hy₂l, abs_of_nonneg hx₀l] at h1
    have h2 : |x₂ - x₀| * y₂ ≤ (2 * (M : ℝ) + 30) * (3 * (D : ℝ)) :=
      mul_le_mul hdx hy₂u hy₂l (by linarith only [hMr])
    have h3 : x₀ * |y₂ - y₀| ≤ (3 * (D : ℝ)) * (2 * (M : ℝ) + 30) :=
      mul_le_mul hx₀u hdy (abs_nonneg _) (by linarith only [hD0])
    linarith only [h1, h2, h3]
  have h2M : |2 * (M : ℝ)| = 2 * (M : ℝ) := abs_of_nonneg (by linarith only [hMr])
  have hdr2_abs : |r2 - r₀| ≤ 2 * (M : ℝ) + 30 := by
    have : r2 - r₀ = ε₁ * (2 * (M : ℝ)) + δr2 := by dsimp only [δr2]; ring
    rw [this]
    have h1 := abs_add_le (ε₁ * (2 * (M : ℝ))) δr2
    rw [abs_mul, hε1_abs, one_mul, h2M] at h1
    linarith only [h1, hr2m]
  have hds2_abs : |s2 - s₀| ≤ 2 * (M : ℝ) + 30 := by
    have : s2 - s₀ = ε₂ * (2 * (M : ℝ)) + δs2 := by dsimp only [δs2]; ring
    rw [this]
    have h1 := abs_add_le (ε₂ * (2 * (M : ℝ))) δs2
    rw [abs_mul, hε2_abs, one_mul, h2M] at h1
    linarith only [h1, hs2m]
  have hdu2_abs : |u2 - u₀| ≤ 2 * (M : ℝ) + 30 := by
    have : u2 - u₀ = ε₃ * (2 * (M : ℝ)) + δu2 := by dsimp only [δu2]; ring
    rw [this]
    have h1 := abs_add_le (ε₃ * (2 * (M : ℝ))) δu2
    rw [abs_mul, hε3_abs, one_mul, h2M] at h1
    linarith only [h1, hu2m]
  have he2_diff_ub : |e22 - e20| ≤ 18 * (D : ℝ) * (2 * (M : ℝ) + 30) := by
    have hsplit : e22 - e20 = (r2 * s2 - r₀ * s₀) + (s2 * u2 - s₀ * u₀) + (u2 * r2 - u₀ * r₀) := by
      dsimp only [e22, e20]; ring
    rw [hsplit]
    have h1 := hpair_ub hr₀.1 hr₀.2 hr2.1 hr2.2 hs₀.1 hs₀.2 hs2.1 hs2.2 hdr2_abs hds2_abs
    have h2 := hpair_ub hs₀.1 hs₀.2 hs2.1 hs2.2 hu₀.1 hu₀.2 hu2.1 hu2.2 hds2_abs hdu2_abs
    have h3 := hpair_ub hu₀.1 hu₀.2 hu2.1 hu2.2 hr₀.1 hr₀.2 hr2.1 hr2.2 hdu2_abs hdr2_abs
    have t1 := abs_add_le ((r2 * s2 - r₀ * s₀) + (s2 * u2 - s₀ * u₀)) (u2 * r2 - u₀ * r₀)
    have t2 := abs_add_le (r2 * s2 - r₀ * s₀) (s2 * u2 - s₀ * u₀)
    linarith only [h1, h2, h3, t1, t2]
  let rM' := r₀ + ε₁ * (M : ℝ)
  let sM' := s₀ + ε₂ * (M : ℝ)
  let uM' := u₀ + ε₃ * (M : ℝ)
  let r2' := r₀ + ε₁ * (2 * (M : ℝ))
  let s2' := s₀ + ε₂ * (2 * (M : ℝ))
  let u2' := u₀ + ε₃ * (2 * (M : ℝ))
  have herrM_ub : |e2M - (rM' * sM' + sM' * uM' + uM' * rM')| ≤ 540 * (D : ℝ) + 8100 := by
    have heq : e2M = (rM' + δrM) * (sM' + δsM) + (sM' + δsM) * (uM' + δuM) + (uM' + δuM) * (rM' + δrM) := by
      dsimp only [e2M, rM', sM', uM', δrM, δsM, δuM]; ring
    rw [heq]
    refine abs_e2_err_le hD0 ?_ ?_ ?_ hrm hsm hum
    · rw [abs_le]; constructor <;> linarith only [hrM.1, hrM.2, hδrM.1, hδrM.2]
    · rw [abs_le]; constructor <;> linarith only [hsM.1, hsM.2, hδsM.1, hδsM.2]
    · rw [abs_le]; constructor <;> linarith only [huM.1, huM.2, hδuM.1, hδuM.2]
  have herr2_ub : |e22 - (r2' * s2' + s2' * u2' + u2' * r2')| ≤ 540 * (D : ℝ) + 8100 := by
    have heq : e22 = (r2' + δr2) * (s2' + δs2) + (s2' + δs2) * (u2' + δu2) + (u2' + δu2) * (r2' + δr2) := by
      dsimp only [e22, r2', s2', u2', δr2, δs2, δu2]; ring
    rw [heq]
    refine abs_e2_err_le hD0 ?_ ?_ ?_ hr2m hs2m hu2m
    · rw [abs_le]; constructor <;> linarith only [hr2.1, hr2.2, hδr2.1, hδr2.2]
    · rw [abs_le]; constructor <;> linarith only [hs2.1, hs2.2, hδs2.1, hδs2.2]
    · rw [abs_le]; constructor <;> linarith only [hu2.1, hu2.2, hδu2.1, hδu2.2]
  let errM := e2M - (rM' * sM' + sM' * uM' + uM' * rM')
  let err2 := e22 - (r2' * s2' + s2' * u2' + u2' * r2')
  have herr_id : 2 * (e2M - e20) - (e22 - e20) =
      -2 * (ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁) * (M : ℝ) ^ 2 + (2 * errM - err2) := by
    dsimp only [e2M, e22, e20, errM, err2, rM', sM', uM', r2', s2', u2']; ring
  have he2_sec_lb : 2 * (M : ℝ) ^ 2 - (1620 * (D : ℝ) + 24300) ≤ |2 * (e2M - e20) - (e22 - e20)| := by
    rw [herr_id]
    have h1 : |-2 * (ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁) * (M : ℝ) ^ 2| ≤
        |-2 * (ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁) * (M : ℝ) ^ 2 + (2 * errM - err2)| + |2 * errM - err2| := by
      calc |-2 * (ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁) * (M : ℝ) ^ 2|
          = |(-2 * (ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁) * (M : ℝ) ^ 2 + (2 * errM - err2)) + -(2 * errM - err2)| := by ring_nf
        _ ≤ _ + |-(2 * errM - err2)| := abs_add_le _ _
        _ = _ + |2 * errM - err2| := by rw [abs_neg]
    have h2 : 2 * (M : ℝ) ^ 2 ≤ |-2 * (ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁) * (M : ℝ) ^ 2| := by
      have : |-2 * (ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁) * (M : ℝ) ^ 2| =
          2 * |ε₁ * ε₂ + ε₂ * ε₃ + ε₃ * ε₁| * (M : ℝ) ^ 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (M : ℝ) ^ 2)]
      rw [this]
      nlinarith only [hσ₂, hMr]
    have h3 : |2 * errM - err2| ≤ 1620 * (D : ℝ) + 24300 := by
      have ha := abs_sub (2 * errM) err2
      have hb : |2 * errM| = 2 * |errM| := by rw [abs_mul, abs_of_nonneg (by norm_num)]
      linarith only [ha, hb, herrM_ub, herr2_ub]
    linarith only [h1, h2, h3]
  have habs_col : |e12 - e10| * |2 * (e2M - e20) - (e22 - e20)| =
      |2 * (e1M - e10) - (e12 - e10)| * |e22 - e20| := by
    rw [← abs_mul, ← abs_mul, hcol]
  have hM2 : (14000000 : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by nlinarith only [hMr]
  have hpos1 : 0 ≤ 2 * (M : ℝ) - 90 := by linarith only [hMr]
  have hpos2 : 0 ≤ 2 * (M : ℝ) ^ 2 - (1620 * (D : ℝ) + 24300) := by linarith only [hM2, hDr]
  have hLHS : (2 * (M : ℝ) - 90) * (2 * (M : ℝ) ^ 2 - (1620 * (D : ℝ) + 24300)) ≤
      |e12 - e10| * |2 * (e2M - e20) - (e22 - e20)| :=
    mul_le_mul he1_diff_lb he2_sec_lb hpos2 (le_trans hpos1 he1_diff_lb)
  have hRHS : |2 * (e1M - e10) - (e12 - e10)| * |e22 - e20| ≤
      270 * (18 * (D : ℝ) * (2 * (M : ℝ) + 30)) :=
    mul_le_mul he1_sec_ub he2_diff_ub (abs_nonneg _) (by norm_num)
  have h1 : 3 * (M : ℝ) ^ 2 / 2 ≤ 2 * (M : ℝ) ^ 2 - (1620 * (D : ℝ) + 24300) := by linarith only [hM2, hDr]
  have h2 : (M : ℝ) ≤ 2 * (M : ℝ) - 90 := by linarith only [hMr]
  have h3 : (M : ℝ) * (3 * (M : ℝ) ^ 2 / 2) ≤
      (2 * (M : ℝ) - 90) * (2 * (M : ℝ) ^ 2 - (1620 * (D : ℝ) + 24300)) :=
    mul_le_mul h2 h1 (by positivity) (by linarith only [hMr])
  have h4 : 2 * (M : ℝ) + 30 ≤ 3 * (M : ℝ) := by linarith only [hMr]
  have h5 : 270 * (18 * (D : ℝ) * (2 * (M : ℝ) + 30)) ≤ 14580 * (D : ℝ) * (M : ℝ) := by
    nlinarith only [h4, hDr]
  have h6 : 14580 * (D : ℝ) < 3 * (M : ℝ) ^ 2 / 2 := by linarith only [hM2, hDr]
  have h7 : 14580 * (D : ℝ) * (M : ℝ) < (M : ℝ) * (3 * (M : ℝ) ^ 2 / 2) := by
    nlinarith only [h6, hMr]
  linarith only [habs_col, hLHS, hRHS, h3, h5, h7]

/-- Vieta's formulas for a monic cubic with three distinct real roots `r < s < u`. -/
private lemma vieta_monic_cubic {P : ℝ[X]} (hmon : P.Monic) (hdeg : P.natDegree = 3)
    {r s u : ℝ} (hrs : r < s) (hsu : s < u)
    (hr : P.eval r = 0) (hs : P.eval s = 0) (hu : P.eval u = 0) :
    r + s + u = -P.coeff 2 ∧ r * s + s * u + u * r = P.coeff 1 := by
  have hdiv : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s) *
      (Polynomial.X - Polynomial.C u) ∣ P := by
    have h1 : Polynomial.X - Polynomial.C r ∣ P := Polynomial.dvd_iff_isRoot.mpr hr
    have h2 : Polynomial.X - Polynomial.C s ∣ P := Polynomial.dvd_iff_isRoot.mpr hs
    have h3 : Polynomial.X - Polynomial.C u ∣ P := Polynomial.dvd_iff_isRoot.mpr hu
    have hcop12 : IsCoprime (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C s) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt hrs)))
    have hcop13 : IsCoprime (Polynomial.X - Polynomial.C r) (Polynomial.X - Polynomial.C u) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt (lt_trans hrs hsu))))
    have hcop23 : IsCoprime (Polynomial.X - Polynomial.C s) (Polynomial.X - Polynomial.C u) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (ne_of_lt hsu)))
    have h12 : (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s) ∣ P :=
      hcop12.mul_dvd h1 h2
    exact (hcop13.mul_left hcop23).mul_dvd h12 h3
  set Q := (Polynomial.X - Polynomial.C r) * (Polynomial.X - Polynomial.C s) * (Polynomial.X - Polynomial.C u)
  have hQmon : Q.Monic :=
    ((Polynomial.monic_X_sub_C r).mul (Polynomial.monic_X_sub_C s)).mul (Polynomial.monic_X_sub_C u)
  have hQdeg : Q.natDegree = 3 := by
    simp [Q, Polynomial.natDegree_mul, Polynomial.monic_X_sub_C, Polynomial.Monic.ne_zero]
  rcases hdiv with ⟨R, hPR⟩
  have hR0 : R ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hPR; exact hmon.ne_zero hPR
  have hRdeg : R.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hQmon.ne_zero hR0
    rw [← hPR, hdeg, hQdeg] at hmul
    omega
  have hRmon : R.Monic := by
    have hlc : P.leadingCoeff = Q.leadingCoeff * R.leadingCoeff := by
      rw [hPR, Polynomial.leadingCoeff_mul]
    rw [hmon.leadingCoeff, hQmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hR1 : R = 1 := Polynomial.eq_one_of_monic_natDegree_zero hRmon hRdeg
  rw [hR1, mul_one] at hPR
  have hQexp : Q = Polynomial.X ^ 3 + Polynomial.C (-(r + s + u)) * Polynomial.X ^ 2 +
      Polynomial.C (r * s + s * u + u * r) * Polynomial.X + Polynomial.C (-(r * s * u)) := by
    dsimp only [Q]
    simp only [map_neg, map_add, map_mul]
    ring
  rw [hQexp] at hPR
  have hc2 : P.coeff 2 = -(r + s + u) := by
    rw [hPR]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  have hc1 : P.coeff 1 = r * s + s * u + u * r := by
    rw [hPR]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_C]
    norm_num
  exact ⟨by linarith, hc1.symm⟩


/-! ### Module 3: 7-interval monotone partition, pigeonhole, and main disproof -/

/-- Wronskian of a monic cubic `Q₁` and a nonzero polynomial `Q₂` of degree ≤ 2 is nonzero of degree ≤ 4. -/
private lemma wronskian_ne_zero_and_deg {Q₁ Q₂ : ℝ[X]}
    (hQ₁mon : Q₁.Monic) (hQ₁deg : Q₁.natDegree = 3)
    (hQ₂deg : Q₂.natDegree ≤ 2) (hQ₂0 : Q₂ ≠ 0) :
    let W := Polynomial.derivative Q₁ * Q₂ - Q₁ * Polynomial.derivative Q₂
    W ≠ 0 ∧ W.natDegree ≤ 4 := by
  intro W
  have hQ₁d_le : (Polynomial.derivative Q₁).natDegree ≤ 2 := by
    have := Polynomial.natDegree_derivative_le Q₁; omega
  have hQ₁d_c2 : (Polynomial.derivative Q₁).coeff 2 = 3 := by
    rw [Polynomial.coeff_derivative]
    have hlc : Q₁.coeff 3 = 1 := by
      have := hQ₁mon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hQ₁deg] at this
    rw [hlc]; norm_num
  have hQ₁d_ne : Polynomial.derivative Q₁ ≠ 0 := by
    intro h0; rw [h0, Polynomial.coeff_zero] at hQ₁d_c2; norm_num at hQ₁d_c2
  have hQ₁d_deg : (Polynomial.derivative Q₁).natDegree = 2 := by
    have hge : 2 ≤ (Polynomial.derivative Q₁).natDegree :=
      Polynomial.le_natDegree_of_ne_zero (by rw [hQ₁d_c2]; norm_num)
    omega
  have hQ₁d_lc : (Polynomial.derivative Q₁).leadingCoeff = 3 := by
    rw [Polynomial.leadingCoeff, hQ₁d_deg, hQ₁d_c2]
  have hWdeg : W.natDegree ≤ 4 := by
    have h1 : (Polynomial.derivative Q₁ * Q₂).natDegree ≤ 4 := by
      calc (Polynomial.derivative Q₁ * Q₂).natDegree
          ≤ (Polynomial.derivative Q₁).natDegree + Q₂.natDegree := Polynomial.natDegree_mul_le
        _ ≤ 2 + 2 := by omega
        _ = 4 := by norm_num
    have h2 : (Q₁ * Polynomial.derivative Q₂).natDegree ≤ 4 := by
      have hQ₂d : (Polynomial.derivative Q₂).natDegree ≤ 1 := by
        have := Polynomial.natDegree_derivative_le Q₂; omega
      calc (Q₁ * Polynomial.derivative Q₂).natDegree
          ≤ Q₁.natDegree + (Polynomial.derivative Q₂).natDegree := Polynomial.natDegree_mul_le
        _ ≤ 3 + 1 := by omega
        _ = 4 := by norm_num
    exact le_trans (Polynomial.natDegree_sub_le _ _) (max_le h1 h2)
  have hWne : W ≠ 0 := by
    intro hW0
    set d := Q₂.natDegree
    have h1deg : (Polynomial.derivative Q₁ * Q₂).natDegree = 2 + d := by
      rw [Polynomial.natDegree_mul hQ₁d_ne hQ₂0, hQ₁d_deg]
    have h1c : (Polynomial.derivative Q₁ * Q₂).coeff (2 + d) = 3 * Q₂.leadingCoeff := by
      have hlc : (Polynomial.derivative Q₁ * Q₂).leadingCoeff =
          (Polynomial.derivative Q₁).leadingCoeff * Q₂.leadingCoeff :=
        Polynomial.leadingCoeff_mul _ _
      rw [Polynomial.leadingCoeff, h1deg] at hlc
      rw [hlc, hQ₁d_lc]
    have h2c : (Q₁ * Polynomial.derivative Q₂).coeff (2 + d) = (d : ℝ) * Q₂.leadingCoeff := by
      by_cases hQ₂d0 : Polynomial.derivative Q₂ = 0
      · have hd0 : d = 0 := by
          by_contra hdne
          have hdpos : 1 ≤ d := Nat.pos_of_ne_zero hdne
          have hcd : (Polynomial.derivative Q₂).coeff (d - 1) = (d : ℝ) * Q₂.leadingCoeff := by
            rw [Polynomial.coeff_derivative]
            have hsub : d - 1 + 1 = d := by omega
            rw [hsub, ← Polynomial.leadingCoeff]
            push_cast [Nat.cast_sub hdpos]
            ring
          rw [hQ₂d0, Polynomial.coeff_zero] at hcd
          have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdne
          exact mul_ne_zero hdR (Polynomial.leadingCoeff_ne_zero.mpr hQ₂0) hcd.symm
        rw [hQ₂d0, mul_zero, Polynomial.coeff_zero, hd0]; simp
      · have hdpos : 1 ≤ d := by
          by_contra hlt
          have hd0 : d = 0 := by omega
          have hconst : Q₂ = Polynomial.C (Q₂.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hd0
          rw [hconst, Polynomial.derivative_C] at hQ₂d0
          exact hQ₂d0 rfl
        have hQ₂d_c : (Polynomial.derivative Q₂).coeff (d - 1) = (d : ℝ) * Q₂.leadingCoeff := by
          rw [Polynomial.coeff_derivative]
          have hsub : d - 1 + 1 = d := by omega
          rw [hsub, ← Polynomial.leadingCoeff]
          push_cast [Nat.cast_sub hdpos]
          ring
        have hQ₂d_deg : (Polynomial.derivative Q₂).natDegree = d - 1 := by
          have hle := Polynomial.natDegree_derivative_le Q₂
          have hge := Polynomial.le_natDegree_of_ne_zero (n := d - 1) (by
            rw [hQ₂d_c]
            exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega))
              (Polynomial.leadingCoeff_ne_zero.mpr hQ₂0))
          omega
        have h2deg : (Q₁ * Polynomial.derivative Q₂).natDegree = 2 + d := by
          rw [Polynomial.natDegree_mul hQ₁mon.ne_zero hQ₂d0, hQ₁deg, hQ₂d_deg]; omega
        have hlc2 : (Q₁ * Polynomial.derivative Q₂).leadingCoeff =
            Q₁.leadingCoeff * (Polynomial.derivative Q₂).leadingCoeff :=
          Polynomial.leadingCoeff_mul _ _
        rw [Polynomial.leadingCoeff, h2deg, hQ₁mon.leadingCoeff, one_mul,
          Polynomial.leadingCoeff, hQ₂d_deg, hQ₂d_c] at hlc2
        exact hlc2
    have hWc : W.coeff (2 + d) = 0 := by rw [hW0, Polynomial.coeff_zero]
    rw [Polynomial.coeff_sub, h1c, h2c] at hWc
    have hfactor : (3 - (d : ℝ)) * Q₂.leadingCoeff = 0 := by linarith
    have h3d : (3 : ℝ) - (d : ℝ) ≠ 0 := by
      have : (d : ℝ) ≤ 2 := by exact_mod_cast hQ₂deg
      linarith
    exact mul_ne_zero h3d (Polynomial.leadingCoeff_ne_zero.mpr hQ₂0) hfactor
  exact ⟨hWne, hWdeg⟩

/-- Interval index of `t` relative to a finite set of excluded points `Z`. -/
private noncomputable def idx (Z : Finset ℝ) (t : ℝ) : ℕ :=
  (Z.filter (· < t)).card

/-- The `ℓ`-th open component of `ℝ \ Z`. -/
private def J (Z : Finset ℝ) (ℓ : Fin 7) : Set ℝ :=
  {t : ℝ | t ∉ Z ∧ idx Z t = ℓ.val}

private lemma ordConnected_J (Z : Finset ℝ) (ℓ : Fin 7) : Set.OrdConnected (J Z ℓ) := by
  refine ⟨fun x hx y hy t ht => ?_⟩
  have hsub_xy : Z.filter (· < x) ⊆ Z.filter (· < y) := by
    intro z hz
    simp only [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, lt_of_lt_of_le hz.2 (le_trans ht.1 ht.2)⟩
  have htZ : t ∉ Z := by
    intro htmem
    have hxt : x < t := lt_of_le_of_ne ht.1 (fun h => hx.1 (h ▸ htmem))
    have hty : t < y := lt_of_le_of_ne ht.2 (fun h => hy.1 (h ▸ htmem))
    have hss : Z.filter (· < x) ⊂ Z.filter (· < y) := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub_xy, fun heq => ?_⟩
      have hmem : t ∈ Z.filter (· < y) := Finset.mem_filter.mpr ⟨htmem, hty⟩
      rw [← heq, Finset.mem_filter] at hmem
      linarith
    have hlt := Finset.card_lt_card hss
    change idx Z x < idx Z y at hlt
    rw [hx.2, hy.2] at hlt
    omega
  have hsub1 : Z.filter (· < x) ⊆ Z.filter (· < t) := by
    intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_of_lt_of_le hz.2 ht.1⟩
  have hsub2 : Z.filter (· < t) ⊆ Z.filter (· < y) := by
    intro z hz; simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_of_lt_of_le hz.2 ht.2⟩
  have hc1 : idx Z x ≤ idx Z t := Finset.card_le_card hsub1
  have hc2 : idx Z t ≤ idx Z y := Finset.card_le_card hsub2
  rw [hx.2] at hc1
  rw [hy.2] at hc2
  exact ⟨htZ, by omega⟩

private lemma convex_J (Z : Finset ℝ) (ℓ : Fin 7) : Convex ℝ (J Z ℓ) :=
  convex_iff_ordConnected.mpr (ordConnected_J Z ℓ)

/-- On each component `J Z ℓ`, the rational function `Q₁ / Q₂` is strictly monotone or strictly antitone. -/
private lemma strictMono_or_strictAnti_on_J {Q₁ Q₂ : ℝ[X]}
    (hQ₂0 : Q₂ ≠ 0)
    (hW0 : Polynomial.derivative Q₁ * Q₂ - Q₁ * Polynomial.derivative Q₂ ≠ 0)
    (ℓ : Fin 7) :
    let W := Polynomial.derivative Q₁ * Q₂ - Q₁ * Polynomial.derivative Q₂
    let Z := Q₂.roots.toFinset ∪ W.roots.toFinset
    StrictMonoOn (fun t => Q₁.eval t / Q₂.eval t) (J Z ℓ) ∨
    StrictAntiOn (fun t => Q₁.eval t / Q₂.eval t) (J Z ℓ) := by
  intro W Z
  set R : ℝ → ℝ := fun t => Q₁.eval t / Q₂.eval t
  have hQ₂ne : ∀ t ∈ J Z ℓ, Q₂.eval t ≠ 0 := by
    intro t ht hev
    apply ht.1
    exact Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ₂0).mpr hev))
  have hWne : ∀ t ∈ J Z ℓ, W.eval t ≠ 0 := by
    intro t ht hev
    apply ht.1
    exact Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hW0).mpr hev))
  have hderiv : ∀ t ∈ J Z ℓ, HasDerivAt R (W.eval t / (Q₂.eval t) ^ 2) t := by
    intro t ht
    have h1 := Q₁.hasDerivAt t
    have h2 := Q₂.hasDerivAt t
    have hdiv := h1.div h2 (hQ₂ne t ht)
    have hWev : W.eval t = (Polynomial.derivative Q₁).eval t * Q₂.eval t -
        Q₁.eval t * (Polynomial.derivative Q₂).eval t := by
      simp [W]
    rwa [← hWev] at hdiv
  have hRcont : ContinuousOn R (J Z ℓ) := fun t ht =>
    (hderiv t ht).continuousAt.continuousWithinAt
  by_cases hpos : ∀ t ∈ J Z ℓ, 0 < W.eval t
  · left
    apply strictMonoOn_of_deriv_pos (convex_J Z ℓ) hRcont
    intro x hx
    have hxJ : x ∈ J Z ℓ := interior_subset hx
    rw [(hderiv x hxJ).deriv]
    exact div_pos (hpos x hxJ) (sq_pos_of_ne_zero (hQ₂ne x hxJ))
  · right
    push Not at hpos
    rcases hpos with ⟨t₀, ht₀J, ht₀le⟩
    have ht₀neg : W.eval t₀ < 0 := lt_of_le_of_ne ht₀le (hWne t₀ ht₀J)
    have hneg : ∀ t ∈ J Z ℓ, W.eval t < 0 := by
      intro t htJ
      by_contra hge
      push Not at hge
      have htpos : 0 < W.eval t := lt_of_le_of_ne hge (hWne t htJ).symm
      rcases le_total t₀ t with hle | hle
      · have hsub : Set.Icc t₀ t ⊆ J Z ℓ := (ordConnected_J Z ℓ).out ht₀J htJ
        obtain ⟨c, hc, hWc⟩ := intermediate_value_Icc hle W.continuous.continuousOn
          ⟨le_of_lt ht₀neg, le_of_lt htpos⟩
        exact hWne c (hsub hc) hWc
      · have hsub : Set.Icc t t₀ ⊆ J Z ℓ := (ordConnected_J Z ℓ).out htJ ht₀J
        obtain ⟨c, hc, hWc⟩ := intermediate_value_Icc' hle W.continuous.continuousOn
          ⟨le_of_lt ht₀neg, le_of_lt htpos⟩
        exact hWne c (hsub hc) hWc
    apply strictAntiOn_of_deriv_neg (convex_J Z ℓ) hRcont
    intro x hx
    have hxJ : x ∈ J Z ℓ := interior_subset hx
    rw [(hderiv x hxJ).deriv]
    exact div_neg_of_neg_of_pos (hneg x hxJ) (sq_pos_of_ne_zero (hQ₂ne x hxJ))

/-- Basis normalization: when `max(deg P₁, deg P₂) = 3`, linearly transform `(P₁, P₂, G)` so `Q₁` is monic of degree 3 and `deg Q₂ ≤ 2`. -/
private lemma normalize_basis {P₁ P₂ : ℝ[X]} {k : ℕ} {G : MvPolynomial (Fin 2) ℝ}
    (hP₁ : P₁.natDegree ≤ 3) (hP₂ : P₂.natDegree ≤ 3)
    (hG : G.IsHomogeneous k)
    (hmax : P₁.natDegree = 3 ∨ P₂.natDegree = 3) :
    ∃ Q₁ Q₂ : ℝ[X], ∃ G' : MvPolynomial (Fin 2) ℝ,
      Q₁.Monic ∧ Q₁.natDegree = 3 ∧ Q₂.natDegree ≤ 2 ∧ G'.IsHomogeneous k ∧
      MvPolynomial.aeval (fun i => ![Q₁, Q₂] i) G' =
        MvPolynomial.aeval (fun i => ![P₁, P₂] i) G := by
  have haux : ∀ {A B : ℝ[X]}, A.natDegree = 3 → B.natDegree ≤ 3 →
      ∃ Q₁ Q₂ : ℝ[X], ∃ a b : ℝ,
        Q₁.Monic ∧ Q₁.natDegree = 3 ∧ Q₂.natDegree ≤ 2 ∧
        Polynomial.C a * Q₁ = A ∧ Polynomial.C b * Q₁ + Q₂ = B := by
    intro A B hA hB
    have hA0 : A ≠ 0 := by intro h0; rw [h0] at hA; simp at hA
    set a := A.leadingCoeff
    have ha0 : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hA0
    set b := B.coeff 3
    set Q₁ := Polynomial.C a⁻¹ * A
    set Q₂ := B - Polynomial.C b * Q₁
    have hQ₁deg : Q₁.natDegree = 3 := by
      rw [Polynomial.natDegree_C_mul (inv_ne_zero ha0), hA]
    have hQ₁mon : Q₁.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ ha0]
    have haQ₁ : Polynomial.C a * Q₁ = A := by
      dsimp only [Q₁]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ ha0, map_one, one_mul]
    have hQ₂le3 : Q₂.natDegree ≤ 3 := by
      refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le hB ?_)
      exact le_trans (Polynomial.natDegree_C_mul_le b Q₁) (by omega)
    have hQ₂c3 : Q₂.coeff 3 = 0 := by
      dsimp only [Q₂]
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      have hQ₁c3 : Q₁.coeff 3 = 1 := by
        have := hQ₁mon.leadingCoeff
        rwa [Polynomial.leadingCoeff, hQ₁deg] at this
      rw [hQ₁c3, mul_one]; ring
    have hQ₂deg : Q₂.natDegree ≤ 2 := by
      by_contra hgt
      have heq3 : Q₂.natDegree = 3 := by omega
      have hQ₂0 : Q₂ ≠ 0 := by intro h0; rw [h0] at heq3; simp at heq3
      have hlc := Polynomial.leadingCoeff_ne_zero.mpr hQ₂0
      rw [Polynomial.leadingCoeff, heq3] at hlc
      exact hlc hQ₂c3
    exact ⟨Q₁, Q₂, a, b, hQ₁mon, hQ₁deg, hQ₂deg, haQ₁, by dsimp only [Q₂]; ring⟩
  have hcomp : ∀ (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ) (Q₁ Q₂ : ℝ[X]),
      MvPolynomial.aeval (fun i => ![Q₁, Q₂] i)
        (MvPolynomial.aeval
          (![MvPolynomial.C a₁₁ * MvPolynomial.X 0 + MvPolynomial.C a₁₂ * MvPolynomial.X 1,
             MvPolynomial.C a₂₁ * MvPolynomial.X 0 + MvPolynomial.C a₂₂ * MvPolynomial.X 1] :
            Fin 2 → MvPolynomial (Fin 2) ℝ) G) =
      MvPolynomial.aeval
        (fun i => ![Polynomial.C a₁₁ * Q₁ + Polynomial.C a₁₂ * Q₂,
                    Polynomial.C a₂₁ * Q₁ + Polynomial.C a₂₂ * Q₂] i) G := by
    intro a₁₁ a₁₂ a₂₁ a₂₂ Q₁ Q₂
    have hhom : (MvPolynomial.aeval (fun i => ![Q₁, Q₂] i)).comp
        (MvPolynomial.aeval
          (![MvPolynomial.C a₁₁ * MvPolynomial.X 0 + MvPolynomial.C a₁₂ * MvPolynomial.X 1,
             MvPolynomial.C a₂₁ * MvPolynomial.X 0 + MvPolynomial.C a₂₂ * MvPolynomial.X 1] :
            Fin 2 → MvPolynomial (Fin 2) ℝ)) =
        MvPolynomial.aeval
          (fun i => ![Polynomial.C a₁₁ * Q₁ + Polynomial.C a₁₂ * Q₂,
                      Polynomial.C a₂₁ * Q₁ + Polynomial.C a₂₂ * Q₂] i) := by
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Polynomial.C_eq_algebraMap]
        simp
      · simp only [AlgHom.comp_apply, MvPolynomial.aeval_X, Polynomial.C_eq_algebraMap]
        simp
    exact AlgHom.congr_fun hhom G
  rcases hmax with h1 | h2
  · obtain ⟨Q₁, Q₂, a, b, hQ₁mon, hQ₁deg, hQ₂deg, haQ₁, hbQ₂⟩ := haux h1 hP₂
    refine ⟨Q₁, Q₂, _, hQ₁mon, hQ₁deg, hQ₂deg, isHomogeneous_linear_subst hG a 0 b 1, ?_⟩
    rw [hcomp a 0 b 1 Q₁ Q₂]
    have harg : (fun i : Fin 2 =>
        ![Polynomial.C a * Q₁ + Polynomial.C 0 * Q₂,
          Polynomial.C b * Q₁ + Polynomial.C 1 * Q₂] i) = (fun i => ![P₁, P₂] i) := by
      ext i; fin_cases i <;> simp [haQ₁, hbQ₂]
    rw [harg]
  · obtain ⟨Q₁, Q₂, a, b, hQ₁mon, hQ₁deg, hQ₂deg, haQ₁, hbQ₂⟩ := haux h2 hP₁
    refine ⟨Q₁, Q₂, _, hQ₁mon, hQ₁deg, hQ₂deg, isHomogeneous_linear_subst hG b 1 a 0, ?_⟩
    rw [hcomp b 1 a 0 Q₁ Q₂]
    have harg : (fun i : Fin 2 =>
        ![Polynomial.C b * Q₁ + Polynomial.C 1 * Q₂,
          Polynomial.C a * Q₁ + Polynomial.C 0 * Q₂] i) = (fun i => ![P₁, P₂] i) := by
      ext i; fin_cases i <;> simp [haQ₁, hbQ₂]
    rw [harg]

/-- Evaluation of a homogeneous binary polynomial at `(x, 0)` scales as `x^k * G(1, 0)`. -/
private lemma homogeneous_eval_zero_right {G : MvPolynomial (Fin 2) ℝ} {k : ℕ}
    (hG : G.IsHomogeneous k) (x : ℝ) :
    MvPolynomial.eval ![x, (0 : ℝ)] G =
      x ^ k * MvPolynomial.eval ![(1 : ℝ), (0 : ℝ)] G := by
  have hsmul : (![x, (0 : ℝ)] : Fin 2 → ℝ) = (fun i => x * ![(1 : ℝ), (0 : ℝ)] i) := by
    ext i; fin_cases i <;> simp
  rw [hsmul]
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro d hd
  have hdeg : d 0 + d 1 = k := by
    have h1 := hG (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using h1
  rw [Fin.prod_univ_two, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow]
  rw [← hdeg, pow_add]
  ring

/-- Helper: extract the 3 sorted elements from a 3-element `Finset ℝ`. -/
private lemma finset_card_three_sorted {s : Finset ℝ} (hs : s.card = 3) :
    let l := s.sort (· ≤ ·)
    have hlen : l.length = 3 := by simp [l, hs]
    l[0]'(by omega) < l[1]'(by omega) ∧
    l[1]'(by omega) < l[2]'(by omega) ∧
    l[0]'(by omega) ∈ s ∧ l[1]'(by omega) ∈ s ∧ l[2]'(by omega) ∈ s ∧
    ∀ t ∈ s, t = l[0]'(by omega) ∨ t = l[1]'(by omega) ∨ t = l[2]'(by omega) := by
  intro l hlen
  have hnd : l.Nodup := s.sort_nodup (· ≤ ·)
  have hst : l.Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hlt : l.Pairwise (· < ·) := by
    rw [List.Nodup] at hnd
    rw [List.pairwise_iff_getElem] at hst hnd ⊢
    intro i j hi hj hij
    exact lt_of_le_of_ne (hst i j hi hj hij) (hnd i j hi hj hij)
  have h01 : l[0]'(by omega) < l[1]'(by omega) :=
    (List.pairwise_iff_getElem.mp hlt) 0 1 (by omega) (by omega) (by omega)
  have h12 : l[1]'(by omega) < l[2]'(by omega) :=
    (List.pairwise_iff_getElem.mp hlt) 1 2 (by omega) (by omega) (by omega)
  have hmem : ∀ i (hi : i < l.length), l[i]'hi ∈ s := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hi)
  refine ⟨h01, h12, hmem 0 (by omega), hmem 1 (by omega), hmem 2 (by omega), ?_⟩
  intro t ht
  have ht' : t ∈ l := (Finset.mem_sort (· ≤ ·)).mpr ht
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht'
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> simp

private lemma eq_of_strictly_increasing_triple {x₁ x₂ x₃ y₁ y₂ y₃ : ℝ}
    (hx12 : x₁ < x₂) (hx23 : x₂ < x₃) (hy12 : y₁ < y₂) (hy23 : y₂ < y₃)
    (hm1 : x₁ = y₁ ∨ x₁ = y₂ ∨ x₁ = y₃)
    (hm2 : x₂ = y₁ ∨ x₂ = y₂ ∨ x₂ = y₃)
    (hm3 : x₃ = y₁ ∨ x₃ = y₂ ∨ x₃ = y₃) :
    x₁ = y₁ ∧ x₂ = y₂ ∧ x₃ = y₃ := by
  rcases hm1 with rfl | rfl | rfl <;> rcases hm2 with rfl | rfl | rfl <;>
    rcases hm3 with rfl | rfl | rfl <;> first | exact ⟨rfl, rfl, rfl⟩ | linarith

end TwoCoordFoldingDisproof

set_option maxHeartbeats 4000000 in
private lemma two_coordinate_polynomial_folding_at_D
    (D : ℕ) (hD_eq : D = 10000000000) (hfold : HEE.HomFold 3 D (3 * D - 1)) : False := by
  open TwoCoordFoldingDisproof in
  set n : ℕ := 3 * D - 1
  obtain ⟨P₁, P₂, hP₁deg, hP₂deg, k, hk, G, hGhom, hsign⟩ := hfold
  set F : ℝ[X] := MvPolynomial.aeval (fun i => ![P₁, P₂] i) G
  have hF0 : F ≠ 0 := by
    intro h0
    have h := hsign 0 (by omega)
    rw [h0] at h
    simp at h
  have hFdeg : F.natDegree ≤ 3 * D :=
    le_trans (natDegree_aeval_le hP₁deg hP₂deg hGhom) (by omega)
  -- At least n distinct roots of F in (0, n)
  have hunit_root : ∀ m ∈ Finset.range n,
      ∃ r ∈ Set.Ioo (m : ℝ) ((m : ℝ) + 1), F.eval r = 0 := by
    intro m hm
    exact exists_root_in_unit_Ioo hsign (Finset.mem_range.mp hm)
  choose rf hrf_mem hrf_ev using hunit_root
  have hrf_inj : Set.InjOn (fun m => if hm : m ∈ Finset.range n then rf m hm else 0)
      (Finset.range n : Set ℕ) := by
    intro m₁ hm₁ m₂ hm₂ heq
    have hm₁' : m₁ ∈ Finset.range n := hm₁
    have hm₂' : m₂ ∈ Finset.range n := hm₂
    simp only [dite_eq_left hm₁', dite_eq_left hm₂'] at heq
    have h1 := hrf_mem m₁ hm₁'
    have h2 := hrf_mem m₂ hm₂'
    rw [← heq] at h2
    have hlt1 : (m₁ : ℝ) < (m₂ : ℝ) + 1 := lt_trans h1.1 h2.2
    have hlt2 : (m₂ : ℝ) < (m₁ : ℝ) + 1 := lt_trans h2.1 h1.2
    have hm12 : m₁ < m₂ + 1 := by exact_mod_cast hlt1
    have hm21 : m₂ < m₁ + 1 := by exact_mod_cast hlt2
    omega
  set rootsIn : Finset ℝ := F.roots.toFinset.filter (fun t => 0 < t ∧ t < (n : ℝ))
  have hrootsIn_card : n ≤ rootsIn.card := by
    have hsub : (Finset.range n).image (fun m => if hm : m ∈ Finset.range n then rf m hm else 0) ⊆
        rootsIn := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
      simp only [dite_eq_left hm]
      have hmem := hrf_mem m hm
      have hm_lt : m < n := Finset.mem_range.mp hm
      have hlt_n : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hm_lt
      refine Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hF0).mpr (hrf_ev m hm)), ?_, ?_⟩
      · linarith [hmem.1, (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      · linarith [hmem.2, hlt_n]
    calc n = (Finset.range n).card := (Finset.card_range n).symm
      _ = ((Finset.range n).image _).card := (Finset.card_image_of_injOn hrf_inj).symm
      _ ≤ rootsIn.card := Finset.card_le_card hsub
  -- At least one of P₁, P₂ has degree 3
  have hmax3 : P₁.natDegree = 3 ∨ P₂.natDegree = 3 := by
    by_contra hnot
    push Not at hnot
    have h1 : P₁.natDegree ≤ 2 := by omega
    have h2 : P₂.natDegree ≤ 2 := by omega
    have hFdeg2 : F.natDegree ≤ 2 * D :=
      le_trans (natDegree_aeval_le h1 h2 hGhom) (by omega)
    have hc : rootsIn.card ≤ F.natDegree := by
      calc rootsIn.card ≤ F.roots.toFinset.card := Finset.card_filter_le _ _
        _ ≤ F.roots.card := Multiset.toFinset_card_le _
        _ ≤ F.natDegree := Polynomial.card_roots' F
    omega
  -- Normalize basis to monic cubic Q₁ and degree ≤ 2 polynomial Q₂
  obtain ⟨Q₁, Q₂, G', hQ₁mon, hQ₁deg, hQ₂deg, hG'hom, hG'eq⟩ :=
    normalize_basis hP₁deg hP₂deg hGhom hmax3
  have hFeq : ∀ t : ℝ, F.eval t = MvPolynomial.eval ![Q₁.eval t, Q₂.eval t] G' := by
    intro t
    have := eval_aeval_eq (P₁ := Q₁) (P₂ := Q₂) G' t
    rwa [hG'eq] at this
  -- Q₂ ≠ 0
  have hQ₂0 : Q₂ ≠ 0 := by
    intro hQ₂zero
    have hQ₁0 : Q₁ ≠ 0 := hQ₁mon.ne_zero
    have hG10 : MvPolynomial.eval ![(1 : ℝ), (0 : ℝ)] G' ≠ 0 := by
      intro h0
      have hFzero : ∀ t : ℝ, F.eval t = 0 := by
        intro t
        rw [hFeq t, hQ₂zero, Polynomial.eval_zero, homogeneous_eval_zero_right hG'hom, h0, mul_zero]
      have h := hsign 0 (by omega)
      simp only [Nat.cast_zero] at h
      rw [hFzero 0] at h
      simp at h
    have hsub : rootsIn ⊆ Q₁.roots.toFinset := by
      intro t ht
      have hFt : F.eval t = 0 :=
        (Polynomial.mem_roots hF0).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp ht).1)
      rw [hFeq t, hQ₂zero, Polynomial.eval_zero, homogeneous_eval_zero_right hG'hom] at hFt
      have hpow0 : Q₁.eval t ^ k = 0 := (mul_eq_zero.mp hFt).resolve_right hG10
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₁0).mpr (eq_zero_of_pow_eq_zero hpow0))
    have hc : rootsIn.card ≤ 3 := by
      calc rootsIn.card ≤ Q₁.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Q₁.roots.card := Multiset.toFinset_card_le _
        _ ≤ Q₁.natDegree := Polynomial.card_roots' Q₁
        _ = 3 := hQ₁deg
    omega
  -- Wronskian W and excluded set Z (|Z| ≤ 6)
  set W : ℝ[X] := Polynomial.derivative Q₁ * Q₂ - Q₁ * Polynomial.derivative Q₂
  have hWprops := wronskian_ne_zero_and_deg hQ₁mon hQ₁deg hQ₂deg hQ₂0
  have hW0 : W ≠ 0 := hWprops.1
  have hWdeg : W.natDegree ≤ 4 := hWprops.2
  set Z : Finset ℝ := Q₂.roots.toFinset ∪ W.roots.toFinset
  have hZcard : Z.card ≤ 6 := by
    calc Z.card ≤ Q₂.roots.toFinset.card + W.roots.toFinset.card := Finset.card_union_le _ _
      _ ≤ Q₂.roots.card + W.roots.card := add_le_add (Multiset.toFinset_card_le _) (Multiset.toFinset_card_le _)
      _ ≤ Q₂.natDegree + W.natDegree := add_le_add (Polynomial.card_roots' _) (Polynomial.card_roots' _)
      _ ≤ 2 + 4 := by omega
      _ = 6 := by norm_num
  have hidx_lt : ∀ t : ℝ, idx Z t < 7 := by
    intro t
    have : idx Z t ≤ Z.card := Finset.card_filter_le _ _
    omega
  -- Univariate readout g(X) = G'(X, 1)
  set g : ℝ[X] := MvPolynomial.eval₂ Polynomial.C ![Polynomial.X, (1 : ℝ[X])] G'
  have hg_deg : g.natDegree ≤ D := le_trans (natDegree_evalX1_le hG'hom) hk
  set R : ℝ → ℝ := fun t => Q₁.eval t / Q₂.eval t
  have hF_hom : ∀ t : ℝ, Q₂.eval t ≠ 0 → F.eval t = Q₂.eval t ^ k * g.eval (R t) := by
    intro t hq2
    rw [hFeq t, homogeneous_eval_eq_pow_mul hG'hom (Q₁.eval t) (Q₂.eval t) hq2]
  have hg0 : g ≠ 0 := by
    intro hgzero
    have hnotall : ∃ m : ℕ, m ≤ 3 ∧ Q₂.eval (m : ℝ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.range 4).image (Nat.cast : ℕ → ℝ) ⊆ Q₂.roots.toFinset := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨m, hm, rfl⟩
        exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₂0).mpr
          (hall m (by have := Finset.mem_range.mp hm; omega)))
      have hc : 4 ≤ Q₂.natDegree := by
        calc 4 = (Finset.range 4).card := (Finset.card_range 4).symm
          _ = ((Finset.range 4).image (Nat.cast : ℕ → ℝ)).card :=
            (Finset.card_image_of_injective _ Nat.cast_injective).symm
          _ ≤ Q₂.roots.toFinset.card := Finset.card_le_card hsub
          _ ≤ Q₂.roots.card := Multiset.toFinset_card_le _
          _ ≤ Q₂.natDegree := Polynomial.card_roots' _
      omega
    rcases hnotall with ⟨m, hm3, hmQ₂⟩
    have hmF : F.eval (m : ℝ) = 0 := by
      rw [hF_hom (m : ℝ) hmQ₂, hgzero, Polynomial.eval_zero, mul_zero]
    have hs := hsign m (by omega)
    rw [hmF] at hs
    simp at hs
  set Λ : Finset ℝ := g.roots.toFinset
  have hΛ_card : Λ.card ≤ D := by
    calc Λ.card ≤ g.roots.card := Multiset.toFinset_card_le _
      _ ≤ g.natDegree := Polynomial.card_roots' _
      _ ≤ D := hg_deg
  -- Roots of F in (0, n) \ Z
  set rootsF : Finset ℝ := rootsIn \ Z
  have hrootsF_card : 3 * D - 7 ≤ rootsF.card := by
    have h1 : rootsIn.card ≤ rootsF.card + Z.card := by
      have hsd : rootsF.card + (rootsIn ∩ Z).card = rootsIn.card :=
        Finset.card_sdiff_add_card_inter rootsIn Z
      have h2 : (rootsIn ∩ Z).card ≤ Z.card := Finset.card_le_card Finset.inter_subset_right
      omega
    omega
  have hrootsF_Q₂ : ∀ t ∈ rootsF, Q₂.eval t ≠ 0 := by
    intro t ht hev
    have hnotZ : t ∉ Z := (Finset.mem_sdiff.mp ht).2
    exact hnotZ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ₂0).mpr hev)))
  have hrootsF_R : ∀ t ∈ rootsF, R t ∈ Λ := by
    intro t ht
    have htIn : t ∈ rootsIn := (Finset.mem_sdiff.mp ht).1
    have hFt : F.eval t = 0 :=
      (Polynomial.mem_roots hF0).mp (Multiset.mem_toFinset.mp (Finset.mem_filter.mp htIn).1)
    have hq2 := hrootsF_Q₂ t ht
    rw [hF_hom t hq2] at hFt
    have hge : g.eval (R t) = 0 := (mul_eq_zero.mp hFt).resolve_left (pow_ne_zero k hq2)
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr hge)
  -- Fibers over Λ have size ≤ 3
  set fiber : ℝ → Finset ℝ := fun lam => rootsF.filter (fun t => R t = lam)
  have hH_props : ∀ lam : ℝ,
      (Q₁ - Polynomial.C lam * Q₂).Monic ∧ (Q₁ - Polynomial.C lam * Q₂).natDegree = 3 := by
    intro lam
    have hlt : (Polynomial.C lam * Q₂).natDegree < Q₁.natDegree := by
      have : (Polynomial.C lam * Q₂).natDegree ≤ Q₂.natDegree := Polynomial.natDegree_C_mul_le lam Q₂
      omega
    exact ⟨hQ₁mon.sub_of_left (Polynomial.degree_lt_degree hlt),
      by rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hQ₁deg]⟩
  have hfiber_le3 : ∀ lam : ℝ, (fiber lam).card ≤ 3 := by
    intro lam
    set H := Q₁ - Polynomial.C lam * Q₂
    have hH := hH_props lam
    have hsub : fiber lam ⊆ H.roots.toFinset := by
      intro t ht
      have htF : t ∈ rootsF := (Finset.mem_filter.mp ht).1
      have hRt : R t = lam := (Finset.mem_filter.mp ht).2
      have hq2 := hrootsF_Q₂ t htF
      have hev : H.eval t = 0 := by
        simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
        have : Q₁.eval t = lam * Q₂.eval t := (div_eq_iff hq2).mp hRt
        linarith
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hH.1.ne_zero).mpr hev)
    calc (fiber lam).card ≤ H.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ H.roots.card := Multiset.toFinset_card_le _
      _ ≤ H.natDegree := Polynomial.card_roots' _
      _ = 3 := hH.2
  -- Λ₃: values in Λ with exactly 3 roots in rootsF
  set Λ₃ : Finset ℝ := Λ.filter (fun lam => (fiber lam).card = 3)
  have hΛ₃_card : D - 7 ≤ Λ₃.card := by
    have hsum : rootsF.card = ∑ lam ∈ Λ, (fiber lam).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext t
        simp only [Finset.mem_biUnion, fiber, Finset.mem_filter]
        exact ⟨fun ht => ⟨R t, hrootsF_R t ht, ht, rfl⟩, fun ⟨_, _, ht, _⟩ => ht⟩
      · intro l₁ _ l₂ _ hne
        exact Finset.disjoint_left.mpr fun t h1 h2 =>
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hsplit : ∑ lam ∈ Λ, (fiber lam).card =
        ∑ lam ∈ Λ₃, (fiber lam).card + ∑ lam ∈ Λ \ Λ₃, (fiber lam).card := by
      rw [← Finset.sum_union Finset.disjoint_sdiff]
      congr 1
      exact (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm
    have h1 : ∑ lam ∈ Λ₃, (fiber lam).card = 3 * Λ₃.card := by
      rw [Finset.sum_congr rfl (fun lam hlam => (Finset.mem_filter.mp hlam).2),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ lam ∈ Λ \ Λ₃, (fiber lam).card ≤ 2 * (Λ \ Λ₃).card := by
      calc ∑ lam ∈ Λ \ Λ₃, (fiber lam).card
          ≤ ∑ _lam ∈ Λ \ Λ₃, 2 := by
            refine Finset.sum_le_sum fun lam hlam => ?_
            have hle := hfiber_le3 lam
            have hne : (fiber lam).card ≠ 3 := by
              intro heq
              exact (Finset.mem_sdiff.mp hlam).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hlam).1, heq⟩)
            omega
        _ = 2 * (Λ \ Λ₃).card := by simp [mul_comm]
    have hsdiff : (Λ \ Λ₃).card + Λ₃.card = Λ.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
    omega
  -- Signature map Λ₃ → Fin 7 × Fin 7 × Fin 7
  obtain ⟨get3, hget3_def⟩ : ∃ f : ℝ → ℝ × ℝ × ℝ, f = fun lam =>
      if h : (fiber lam).card = 3 then
        let l := (fiber lam).sort (· ≤ ·)
        have hlen : l.length = 3 := by simp [l, h]
        (l[0]'(by omega), l[1]'(by omega), l[2]'(by omega))
      else (0, 0, 0) := ⟨_, rfl⟩
  have hget3 : ∀ lam ∈ Λ₃,
      let t := get3 lam
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      t.1 ∈ fiber lam ∧ t.2.1 ∈ fiber lam ∧ t.2.2 ∈ fiber lam ∧
      ∀ x ∈ fiber lam, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro lam hlam
    have hcard : (fiber lam).card = 3 := (Finset.mem_filter.mp hlam).2
    have hsort := finset_card_three_sorted hcard
    rw [hget3_def]
    dsimp only
    rw [dite_eq_left hcard]
    exact hsort
  let sig : ℝ → Fin 7 × Fin 7 × Fin 7 := fun lam =>
    let t := get3 lam
    (⟨idx Z t.1, hidx_lt t.1⟩, ⟨idx Z t.2.1, hidx_lt t.2.1⟩, ⟨idx Z t.2.2, hidx_lt t.2.2⟩)
  -- Pigeonhole over Fin 7 × Fin 7 × Fin 7 (343 buckets)
  have hpig : ∃ abc : Fin 7 × Fin 7 × Fin 7,
      29000000 ≤ (Λ₃.filter (fun lam => sig lam = abc)).card := by
    by_contra hall
    push Not at hall
    have hsum : Λ₃.card =
        ∑ abc ∈ (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)),
          (Λ₃.filter (fun lam => sig lam = abc)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext lam; simp
      · intro x _ y _ hxy
        exact Finset.disjoint_left.mpr fun lam h1 h2 =>
          hxy ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    have hle : ∑ abc ∈ (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)),
        (Λ₃.filter (fun lam => sig lam = abc)).card ≤
        ∑ _abc ∈ (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)), 28999999 := by
      refine Finset.sum_le_sum fun abc _ => by have := hall abc; omega
    have hcard_univ : (Finset.univ : Finset (Fin 7 × Fin 7 × Fin 7)).card = 343 := by
      simp [Fintype.card_prod]
    rw [Finset.sum_const, smul_eq_mul, hcard_univ] at hle
    omega
  rcases hpig with ⟨⟨a, b, c⟩, hScard⟩
  obtain ⟨S, hS_def⟩ : ∃ S : Finset ℝ, S = Λ₃.filter (fun lam => sig lam = (a, b, c)) := ⟨_, rfl⟩
  have hS_sub_Λ : ∀ lam ∈ S, lam ∈ Λ := by
    intro lam hlam
    rw [hS_def] at hlam
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hlam).1).1
  rw [← hS_def] at hScard
  obtain ⟨K, hK_def⟩ : ∃ K : ℕ, K = S.card := ⟨_, rfl⟩
  rw [← hK_def] at hScard
  set M : ℕ := (K - 1) / 2
  have hM_ge : 14000000 ≤ M := by omega
  have h2M_lt : 2 * M < K := by omega
  obtain ⟨lams, hlams_def⟩ : ∃ lams : List ℝ, lams = S.sort (· ≤ ·) := ⟨_, rfl⟩
  have hlams_len : lams.length = K := by rw [hlams_def, hK_def, Finset.length_sort]
  have hlams_lt : ∀ i j (hi : i < K) (hj : j < K), i < j →
      lams[i]'(by omega) < lams[j]'(by omega) := by
    have hnd : lams.Nodup := hlams_def ▸ S.sort_nodup (· ≤ ·)
    have hst : lams.Pairwise (· ≤ ·) := hlams_def ▸ S.pairwise_sort (· ≤ ·)
    rw [List.Nodup] at hnd
    rw [List.pairwise_iff_getElem] at hst hnd
    intro i j hi hj hij
    exact lt_of_le_of_ne (hst i j (by omega) (by omega) hij) (hnd i j (by omega) (by omega) hij)
  have hlams_mem : ∀ i (hi : i < K), lams[i]'(by omega) ∈ S := fun i hi =>
    (Finset.mem_sort (· ≤ ·)).mp (hlams_def ▸ List.getElem_mem (l := lams) (n := i) (by omega))
  -- Strict monotonicity / antitonicity on J Z a, J Z b, J Z c
  have hmono_a := strictMono_or_strictAnti_on_J hQ₂0 hW0 a
  have hmono_b := strictMono_or_strictAnti_on_J hQ₂0 hW0 b
  have hmono_c := strictMono_or_strictAnti_on_J hQ₂0 hW0 c
  -- For every i < K, get3 (lams[i]) lies in J Z a × J Z b × J Z c
  have hbranch_mem : ∀ i (hi : i < K),
      let lam := lams[i]'(by omega)
      let t := get3 lam
      t.1 ∈ J Z a ∧ t.2.1 ∈ J Z b ∧ t.2.2 ∈ J Z c ∧
      t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧
      0 < t.1 ∧ t.1 < (n : ℝ) ∧ 0 < t.2.1 ∧ t.2.1 < (n : ℝ) ∧ 0 < t.2.2 ∧ t.2.2 < (n : ℝ) ∧
      R t.1 = lam ∧ R t.2.1 = lam ∧ R t.2.2 = lam := by
    intro i hi
    have hS : lams[i]'(by omega) ∈ Λ₃.filter (fun lam => sig lam = (a, b, c)) :=
      hS_def ▸ hlams_mem i hi
    have hL3 : lams[i]'(by omega) ∈ Λ₃ := (Finset.mem_filter.mp hS).1
    have hsig : sig (lams[i]'(by omega)) = (a, b, c) := (Finset.mem_filter.mp hS).2
    have hg3 := hget3 _ hL3
    have ha_eq : idx Z (get3 (lams[i]'(by omega))).1 = a.val :=
      congrArg Fin.val (congrArg Prod.fst hsig)
    have hb_eq : idx Z (get3 (lams[i]'(by omega))).2.1 = b.val :=
      congrArg Fin.val (congrArg Prod.fst (congrArg Prod.snd hsig))
    have hc_eq : idx Z (get3 (lams[i]'(by omega))).2.2 = c.val :=
      congrArg Fin.val (congrArg Prod.snd (congrArg Prod.snd hsig))
    have h1F := Finset.mem_filter.mp hg3.2.2.1
    have h2F := Finset.mem_filter.mp hg3.2.2.2.1
    have h3F := Finset.mem_filter.mp hg3.2.2.2.2.1
    have h1In := Finset.mem_sdiff.mp h1F.1
    have h2In := Finset.mem_sdiff.mp h2F.1
    have h3In := Finset.mem_sdiff.mp h3F.1
    have h1b := (Finset.mem_filter.mp h1In.1).2
    have h2b := (Finset.mem_filter.mp h2In.1).2
    have h3b := (Finset.mem_filter.mp h3In.1).2
    exact ⟨⟨h1In.2, ha_eq⟩, ⟨h2In.2, hb_eq⟩, ⟨h3In.2, hc_eq⟩,
      hg3.1, hg3.2.1, h1b.1, h1b.2, h2b.1, h2b.2, h3b.1, h3b.2, h1F.2, h2F.2, h3F.2⟩
  -- a, b, c are pairwise distinct (injectivity of R on each J Z ℓ)
  have hab_ne : a ≠ b := by
    intro heq
    have h0 := hbranch_mem 0 (by omega)
    have h2J : (get3 (lams[0]'(by omega))).2.1 ∈ J Z a := heq.symm ▸ h0.2.1
    have hR := h0.2.2.2.2.2.2.2.2.2.2.2.1.trans h0.2.2.2.2.2.2.2.2.2.2.2.2.1.symm
    rcases hmono_a with hm | ha'
    · exact ne_of_lt (hm h0.1 h2J h0.2.2.2.1) hR
    · exact ne_of_gt (ha' h0.1 h2J h0.2.2.2.1) hR
  have hbc_ne : b ≠ c := by
    intro heq
    have h0 := hbranch_mem 0 (by omega)
    have h3J : (get3 (lams[0]'(by omega))).2.2 ∈ J Z b := heq.symm ▸ h0.2.2.1
    have hR := h0.2.2.2.2.2.2.2.2.2.2.2.2.1.trans h0.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
    rcases hmono_b with hm | ha'
    · exact ne_of_lt (hm h0.2.1 h3J h0.2.2.2.2.1) hR
    · exact ne_of_gt (ha' h0.2.1 h3J h0.2.2.2.2.1) hR
  have hac_ne : a ≠ c := by
    intro heq
    have h0 := hbranch_mem 0 (by omega)
    have h3J : (get3 (lams[0]'(by omega))).2.2 ∈ J Z a := heq.symm ▸ h0.2.2.1
    have hR := h0.2.2.2.2.2.2.2.2.2.2.2.1.trans h0.2.2.2.2.2.2.2.2.2.2.2.2.2.symm
    rcases hmono_a with hm | ha'
    · exact ne_of_lt (hm h0.1 h3J (lt_trans h0.2.2.2.1 h0.2.2.2.2.1)) hR
    · exact ne_of_gt (ha' h0.1 h3J (lt_trans h0.2.2.2.1 h0.2.2.2.2.1)) hR
  -- Continuity of R on any J Z ℓ
  have hR_cont_J : ∀ ℓ : Fin 7, ContinuousOn R (J Z ℓ) := by
    intro ℓ
    refine ContinuousOn.div Q₁.continuous.continuousOn Q₂.continuous.continuousOn ?_
    intro t ht hev
    exact ht.1 (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hQ₂0).mpr hev)))
  -- Key convexity lemma: any λ' ∈ Λ with lams[0] < λ' < lams[j] belongs to S!
  have hcont_S : ∀ (j : ℕ) (hj : j < K) (lam' : ℝ),
      lam' ∈ Λ → lams[0]'(by omega) < lam' → lam' < lams[j]'(by omega) → lam' ∈ S := by
    intro j hj lam' hlam' hlt0 hltj
    -- Find preimages in J Z a, J Z b, J Z c via IVT
    have hex_pre : ∀ (ℓ : Fin 7) (x₀ xj : ℝ),
        x₀ ∈ J Z ℓ → xj ∈ J Z ℓ →
        0 < x₀ → x₀ < (n : ℝ) → 0 < xj → xj < (n : ℝ) →
        R x₀ = lams[0]'(by omega) → R xj = lams[j]'(by omega) →
        ∃ t ∈ J Z ℓ, 0 < t ∧ t < (n : ℝ) ∧ R t = lam' := by
      intro ℓ x₀ xj hx₀ hxj hx₀p hx₀n hxjp hxjn hR0 hRj
      have hmem : lam' ∈ Set.Icc (R x₀) (R xj) :=
        ⟨by linarith [hR0, hlt0], by linarith [hRj, hltj]⟩
      rcases le_total x₀ xj with hle | hle
      · have hsub : Set.Icc x₀ xj ⊆ J Z ℓ := (ordConnected_J Z ℓ).out hx₀ hxj
        obtain ⟨t, ht, hRt⟩ := intermediate_value_Icc hle ((hR_cont_J ℓ).mono hsub) hmem
        exact ⟨t, hsub ht, by linarith [ht.1, hx₀p], by linarith [ht.2, hxjn], hRt⟩
      · have hsub : Set.Icc xj x₀ ⊆ J Z ℓ := (ordConnected_J Z ℓ).out hxj hx₀
        obtain ⟨t, ht, hRt⟩ := intermediate_value_Icc' hle ((hR_cont_J ℓ).mono hsub) hmem
        exact ⟨t, hsub ht, by linarith [ht.1, hxjp], by linarith [ht.2, hx₀n], hRt⟩
    have h0 := hbranch_mem 0 (by omega)
    have hjb := hbranch_mem j hj
    obtain ⟨ta, htaJ, htap, htan, hRta⟩ := hex_pre a _ _ h0.1 hjb.1
      h0.2.2.2.2.2.1 h0.2.2.2.2.2.2.1 hjb.2.2.2.2.2.1 hjb.2.2.2.2.2.2.1
      h0.2.2.2.2.2.2.2.2.2.2.2.1 hjb.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨tb, htbJ, htbp, htbn, hRtb⟩ := hex_pre b _ _ h0.2.1 hjb.2.1
      h0.2.2.2.2.2.2.2.1 h0.2.2.2.2.2.2.2.2.1 hjb.2.2.2.2.2.2.2.1 hjb.2.2.2.2.2.2.2.2.1
      h0.2.2.2.2.2.2.2.2.2.2.2.2.1 hjb.2.2.2.2.2.2.2.2.2.2.2.2.1
    obtain ⟨tc, htcJ, htcp, htcn, hRtc⟩ := hex_pre c _ _ h0.2.2.1 hjb.2.2.1
      h0.2.2.2.2.2.2.2.2.2.1 h0.2.2.2.2.2.2.2.2.2.2.1 hjb.2.2.2.2.2.2.2.2.2.1 hjb.2.2.2.2.2.2.2.2.2.2.1
      h0.2.2.2.2.2.2.2.2.2.2.2.2.2 hjb.2.2.2.2.2.2.2.2.2.2.2.2.2
    -- ta, tb, tc are all in fiber lam'
    have hmem_fib : ∀ (ℓ : Fin 7) (t : ℝ), t ∈ J Z ℓ → 0 < t → t < (n : ℝ) → R t = lam' →
        t ∈ fiber lam' := by
      intro ℓ t htJ htp htn hRt
      have hq2 : Q₂.eval t ≠ 0 := fun hev =>
        htJ.1 (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₂0).mpr hev)))
      have hg_ev : g.eval lam' = 0 :=
        (Polynomial.mem_roots hg0).mp (Multiset.mem_toFinset.mp hlam')
      have hF_ev : F.eval t = 0 := by rw [hF_hom t hq2, hRt, hg_ev, mul_zero]
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF0).mpr hF_ev),
          htp, htn⟩, htJ.1⟩, hRt⟩
    have hta_f := hmem_fib a ta htaJ htap htan hRta
    have htb_f := hmem_fib b tb htbJ htbp htbn hRtb
    have htc_f := hmem_fib c tc htcJ htcp htcn hRtc
    -- Since a < b < c (or just pairwise distinct), ta, tb, tc are pairwise distinct and ordered
    have ha_lt_b : a.val < b.val := by
      have hle : idx Z (get3 (lams[0]'(by omega))).1 ≤ idx Z (get3 (lams[0]'(by omega))).2.1 :=
        Finset.card_le_card fun z hz => by
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 h0.2.2.2.1⟩
      rw [h0.1.2, h0.2.1.2] at hle
      exact lt_of_le_of_ne hle (fun h => hab_ne (Fin.ext h))
    have hb_lt_c : b.val < c.val := by
      have hle : idx Z (get3 (lams[0]'(by omega))).2.1 ≤ idx Z (get3 (lams[0]'(by omega))).2.2 :=
        Finset.card_le_card fun z hz => by
          simp only [Finset.mem_filter] at hz ⊢
          exact ⟨hz.1, lt_trans hz.2 h0.2.2.2.2.1⟩
      rw [h0.2.1.2, h0.2.2.1.2] at hle
      exact lt_of_le_of_ne hle (fun h => hbc_ne (Fin.ext h))
    have hta_lt_tb : ta < tb := by
      by_contra hge
      push Not at hge
      have hle : idx Z tb ≤ idx Z ta := Finset.card_le_card fun z hz => by
        simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_of_lt_of_le hz.2 hge⟩
      rw [htaJ.2, htbJ.2] at hle; omega
    have htb_lt_tc : tb < tc := by
      by_contra hge
      push Not at hge
      have hle : idx Z tc ≤ idx Z tb := Finset.card_le_card fun z hz => by
        simp only [Finset.mem_filter] at hz ⊢; exact ⟨hz.1, lt_of_lt_of_le hz.2 hge⟩
      rw [htbJ.2, htcJ.2] at hle; omega
    have hcard3 : (fiber lam').card = 3 := by
      have hsub : ({ta, tb, tc} : Finset ℝ) ⊆ fiber lam' := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have h3 : ({ta, tb, tc} : Finset ℝ).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [ne_of_lt htb_lt_tc]
        · simp [ne_of_lt hta_lt_tb, ne_of_lt (lt_trans hta_lt_tb htb_lt_tc)]
      have hle := hfiber_le3 lam'
      have hge := Finset.card_le_card hsub
      omega
    have hL3' : lam' ∈ Λ₃ := Finset.mem_filter.mpr ⟨hlam', hcard3⟩
    have hg3' := hget3 lam' hL3'
    -- Since fiber lam' = {ta, tb, tc} and both triples are strictly increasing, get3 lam' = (ta, tb, tc)
    have hfib_eq : fiber lam' = {ta, tb, tc} := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        by_contra hnot
        have hsub : insert x ({ta, tb, tc} : Finset ℝ) ⊆ fiber lam' := by
          intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl | rfl | rfl <;> assumption
        have h3 : ({ta, tb, tc} : Finset ℝ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ne_of_lt htb_lt_tc]
          · simp [ne_of_lt hta_lt_tb, ne_of_lt (lt_trans hta_lt_tb htb_lt_tc)]
        have hc4 := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem hnot, h3] at hc4
        omega
      · rw [hcard3]
        have h3 : ({ta, tb, tc} : Finset ℝ).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simp [ne_of_lt htb_lt_tc]
          · simp [ne_of_lt hta_lt_tb, ne_of_lt (lt_trans hta_lt_tb htb_lt_tc)]
        omega
    have htriple : (get3 lam').1 = ta ∧ (get3 lam').2.1 = tb ∧ (get3 lam').2.2 = tc := by
      have hm1 : (get3 lam').1 ∈ ({ta, tb, tc} : Finset ℝ) := hfib_eq ▸ hg3'.2.2.1
      have hm2 : (get3 lam').2.1 ∈ ({ta, tb, tc} : Finset ℝ) := hfib_eq ▸ hg3'.2.2.2.1
      have hm3 : (get3 lam').2.2 ∈ ({ta, tb, tc} : Finset ℝ) := hfib_eq ▸ hg3'.2.2.2.2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hm3
      exact eq_of_strictly_increasing_triple hg3'.1 hg3'.2.1 hta_lt_tb htb_lt_tc hm1 hm2 hm3
    have hta_eq := htriple.1
    have htb_eq := htriple.2.1
    have htc_eq := htriple.2.2
    rw [hS_def]
    refine Finset.mem_filter.mpr ⟨hL3', ?_⟩
    dsimp only [sig]
    rw [hta_eq, htb_eq, htc_eq]
    exact Prod.ext (Fin.ext htaJ.2) (Prod.ext (Fin.ext htbJ.2) (Fin.ext htcJ.2))
  -- Branch linearity helper: for any branch x : ℕ → ℝ in J Z ℓ with R (x i) = lams[i],
  -- there is ε ∈ {-1, 1} such that |(x j - x 0) - ε * j| ≤ 30 for all 0 < j < K.
  have hbranch_linear : ∀ (ℓ : Fin 7) (x : ℕ → ℝ),
      (StrictMonoOn R (J Z ℓ) ∨ StrictAntiOn R (J Z ℓ)) →
      (∀ i (hi : i < K), x i ∈ J Z ℓ ∧ 0 < x i ∧ x i < (n : ℝ) ∧ R (x i) = lams[i]'(by omega)) →
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ j (hj : j < K), 0 < j → |(x j - x 0) - ε * (j : ℝ)| ≤ 30 := by
    intro ℓ x hmono hx
    have hcount : ∀ (j : ℕ) (hj : j < K), 0 < j →
        ∀ (hinc : (∀ i (hi : i < K), ∀ i' (hi' : i' < K), i < i' → x i < x i') ∨
                  (∀ i (hi : i < K), ∀ i' (hi' : i' < K), i < i' → x i' < x i)),
        (F.roots.toFinset.filter (fun t => min (x 0) (x j) < t ∧ t < max (x 0) (x j))).card = j - 1 := by
      intro j hj hjpos hord
      set I := F.roots.toFinset.filter (fun t => min (x 0) (x j) < t ∧ t < max (x 0) (x j))
      have heq_img : I = (Finset.Ioo 0 j).image x := by
        ext t
        simp only [I, Finset.mem_filter, Finset.mem_image, Finset.mem_Ioo]
        constructor
        · rintro ⟨htF, htmin, htmax⟩
          have htJ : t ∈ J Z ℓ := by
            have h0J := (hx 0 (by omega)).1
            have hjJ := (hx j hj).1
            rcases le_total (x 0) (x j) with hle | hle
            · rw [min_eq_left hle] at htmin; rw [max_eq_right hle] at htmax
              exact (ordConnected_J Z ℓ).out h0J hjJ ⟨le_of_lt htmin, le_of_lt htmax⟩
            · rw [min_eq_right hle] at htmin; rw [max_eq_left hle] at htmax
              exact (ordConnected_J Z ℓ).out hjJ h0J ⟨le_of_lt htmin, le_of_lt htmax⟩
          have hq2 : Q₂.eval t ≠ 0 := fun hev =>
            htJ.1 (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₂0).mpr hev)))
          have hFev : F.eval t = 0 := (Polynomial.mem_roots hF0).mp (Multiset.mem_toFinset.mp htF)
          rw [hF_hom t hq2] at hFev
          have hlam'_mem : R t ∈ Λ :=
            Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hg0).mpr
              ((mul_eq_zero.mp hFev).resolve_left (pow_ne_zero k hq2)))
          have hR_between : lams[0]'(by omega) < R t ∧ R t < lams[j]'(by omega) := by
            have h0p := hx 0 (by omega)
            have hjp := hx j hj
            rcases hmono with hm | ha'
            · have h0j : x 0 < x j := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · have hR := congrArg R heq; rw [h0p.2.2.2, hjp.2.2.2] at hR
                  exact ne_of_lt (hlams_lt 0 j (by omega) hj hjpos) hR.symm
                · have := hm hjp.1 h0p.1 hlt; rw [h0p.2.2.2, hjp.2.2.2] at this
                  linarith [hlams_lt 0 j (by omega) hj hjpos]
              rw [min_eq_left (le_of_lt h0j)] at htmin
              rw [max_eq_right (le_of_lt h0j)] at htmax
              exact ⟨by rw [← h0p.2.2.2]; exact hm h0p.1 htJ htmin,
                     by rw [← hjp.2.2.2]; exact hm htJ hjp.1 htmax⟩
            · have hj0 : x j < x 0 := by
                by_contra hge; push Not at hge
                rcases eq_or_lt_of_le hge with heq | hlt
                · have hR := congrArg R heq; rw [h0p.2.2.2, hjp.2.2.2] at hR
                  exact ne_of_lt (hlams_lt 0 j (by omega) hj hjpos) hR
                · have := ha' h0p.1 hjp.1 hlt; rw [h0p.2.2.2, hjp.2.2.2] at this
                  linarith [hlams_lt 0 j (by omega) hj hjpos]
              rw [min_eq_right (le_of_lt hj0)] at htmin
              rw [max_eq_left (le_of_lt hj0)] at htmax
              exact ⟨by rw [← h0p.2.2.2]; exact ha' htJ h0p.1 htmax,
                     by rw [← hjp.2.2.2]; exact ha' hjp.1 htJ htmin⟩
          have hS_mem : R t ∈ S := hcont_S j hj (R t) hlam'_mem hR_between.1 hR_between.2
          have hlist_mem : R t ∈ lams := hlams_def.symm ▸ (Finset.mem_sort (· ≤ ·)).mpr hS_mem
          obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hlist_mem
          have hiK : i < K := by omega
          have hi_gt0 : 0 < i := by
            by_contra hle; have hi0 : i = 0 := by omega
            subst hi0; linarith [hR_between.1, hi_eq]
          have hi_ltj : i < j := by
            by_contra hge; push Not at hge
            rcases eq_or_lt_of_le hge with rfl | hlt
            · linarith [hR_between.2, hi_eq]
            · linarith [hlams_lt j i hj hiK hlt, hR_between.2, hi_eq]
          have hxt : x i = t := by
            have hxi := hx i hiK
            have hReq : R (x i) = R t := hxi.2.2.2.trans hi_eq
            rcases hmono with hm | ha'
            · exact hm.injOn hxi.1 htJ hReq
            · exact ha'.injOn hxi.1 htJ hReq
          exact ⟨i, ⟨hi_gt0, hi_ltj⟩, hxt⟩
        · rintro ⟨i, ⟨hi0, hij⟩, rfl⟩
          have hiK : i < K := lt_trans hij hj
          have hxi := hx i hiK
          have hq2 : Q₂.eval (x i) ≠ 0 := fun hev =>
            hxi.1.1 (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₂0).mpr hev)))
          have hlam_i : lams[i]'(by omega) ∈ Λ := hS_sub_Λ _ (hlams_mem i hiK)
          have hFev : F.eval (x i) = 0 := by
            rw [hF_hom (x i) hq2, hxi.2.2.2,
              (Polynomial.mem_roots hg0).mp (Multiset.mem_toFinset.mp hlam_i), mul_zero]
          refine ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hF0).mpr hFev), ?_⟩
          rcases hord with hinc | hdec
          · have h1 := hinc 0 (by omega) i hiK hi0
            have h2 := hinc i hiK j hj hij
            rw [min_eq_left (le_of_lt (lt_trans h1 h2)), max_eq_right (le_of_lt (lt_trans h1 h2))]
            exact ⟨h1, h2⟩
          · have h1 := hdec 0 (by omega) i hiK hi0
            have h2 := hdec i hiK j hj hij
            rw [min_eq_right (le_of_lt (lt_trans h2 h1)), max_eq_left (le_of_lt (lt_trans h2 h1))]
            exact ⟨h2, h1⟩
      rw [heq_img, Finset.card_image_of_injOn]
      · simp [Nat.card_Ioo]
      · intro i₁ hi₁ i₂ hi₂ heq
        have h1 := Finset.mem_Ioo.mp hi₁
        have h2 := Finset.mem_Ioo.mp hi₂
        have h1K : i₁ < K := lt_trans h1.2 hj
        have h2K : i₂ < K := lt_trans h2.2 hj
        rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
        · rcases hord with hinc | hdec
          · exact absurd heq (ne_of_lt (hinc i₁ h1K i₂ h2K hlt))
          · exact absurd heq (ne_of_gt (hdec i₁ h1K i₂ h2K hlt))
        · rfl
        · rcases hord with hinc | hdec
          · exact absurd heq (ne_of_gt (hinc i₂ h2K i₁ h1K hgt))
          · exact absurd heq (ne_of_lt (hdec i₂ h2K i₁ h1K hgt))
    rcases hmono with hm | ha'
    · refine ⟨1, Or.inl rfl, fun j hj hjpos => ?_⟩
      have hinc : ∀ i (hi : i < K), ∀ i' (hi' : i' < K), i < i' → x i < x i' := by
        intro i hi i' hi' hii'
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hR := congrArg R heq; rw [(hx i hi).2.2.2, (hx i' hi').2.2.2] at hR
          exact ne_of_lt (hlams_lt i i' hi hi' hii') hR.symm
        · have := hm (hx i' hi').1 (hx i hi).1 hlt
          rw [(hx i hi).2.2.2, (hx i' hi').2.2.2] at this
          linarith [hlams_lt i i' hi hi' hii']
      have h0j := hinc 0 (by omega) j hj hjpos
      have hc := hcount j hj hjpos (Or.inl hinc)
      rw [min_eq_left (le_of_lt h0j), max_eq_right (le_of_lt h0j)] at hc
      have hdens := root_density_bounds hF0 hFdeg hsign
        (le_of_lt (hx 0 (by omega)).2.1) (le_of_lt h0j) (le_of_lt (hx j hj).2.2.1)
      rw [hc] at hdens
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hjpos]; simp
      rw [hcast] at hdens
      rw [one_mul, abs_le]
      constructor <;> linarith [hdens.1, hdens.2]
    · refine ⟨-1, Or.inr rfl, fun j hj hjpos => ?_⟩
      have hdec : ∀ i (hi : i < K), ∀ i' (hi' : i' < K), i < i' → x i' < x i := by
        intro i hi i' hi' hii'
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with heq | hlt
        · have hR := congrArg R heq; rw [(hx i hi).2.2.2, (hx i' hi').2.2.2] at hR
          exact ne_of_lt (hlams_lt i i' hi hi' hii') hR
        · have := ha' (hx i hi).1 (hx i' hi').1 hlt
          rw [(hx i hi).2.2.2, (hx i' hi').2.2.2] at this
          linarith [hlams_lt i i' hi hi' hii']
      have hj0 := hdec 0 (by omega) j hj hjpos
      have hc := hcount j hj hjpos (Or.inr hdec)
      rw [min_eq_right (le_of_lt hj0), max_eq_left (le_of_lt hj0)] at hc
      have hdens := root_density_bounds hF0 hFdeg hsign
        (le_of_lt (hx j hj).2.1) (le_of_lt hj0) (le_of_lt (hx 0 (by omega)).2.2.1)
      rw [hc] at hdens
      have hcast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by
        rw [Nat.cast_sub hjpos]; simp
      rw [hcast] at hdens
      rw [abs_le]
      constructor <;> linarith [hdens.1, hdens.2]
  -- Apply branch linearity to r, s, u
  let rseq : ℕ → ℝ := fun i => if hi : i < K then (get3 (lams[i]'(by omega))).1 else 0
  let sseq : ℕ → ℝ := fun i => if hi : i < K then (get3 (lams[i]'(by omega))).2.1 else 0
  let useq : ℕ → ℝ := fun i => if hi : i < K then (get3 (lams[i]'(by omega))).2.2 else 0
  obtain ⟨ε₁, hε₁, hr_lin⟩ := hbranch_linear a rseq hmono_a (fun i hi => by
    have h := hbranch_mem i hi
    simp only [rseq, dite_eq_left hi]
    exact ⟨h.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨ε₂, hε₂, hs_lin⟩ := hbranch_linear b sseq hmono_b (fun i hi => by
    have h := hbranch_mem i hi
    simp only [sseq, dite_eq_left hi]
    exact ⟨h.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  obtain ⟨ε₃, hε₃, hu_lin⟩ := hbranch_linear c useq hmono_c (fun i hi => by
    have h := hbranch_mem i hi
    simp only [useq, dite_eq_left hi]
    exact ⟨h.2.2.1, h.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩)
  -- Vieta identities at j = 0, M, 2*M
  have hvieta_at : ∀ i (hi : i < K),
      rseq i + sseq i + useq i = -(Q₁.coeff 2 - lams[i]'(by omega) * Q₂.coeff 2) ∧
      rseq i * sseq i + sseq i * useq i + useq i * rseq i =
        Q₁.coeff 1 - lams[i]'(by omega) * Q₂.coeff 1 := by
    intro i hi
    have h := hbranch_mem i hi
    set lam := lams[i]'(by omega)
    set H := Q₁ - Polynomial.C lam * Q₂
    have hH := hH_props lam
    have hroot : ∀ t : ℝ, t ∈ J Z a ∨ t ∈ J Z b ∨ t ∈ J Z c → R t = lam → H.eval t = 0 := by
      intro t ht hRt
      have htZ : t ∉ Z := by rcases ht with h1 | h1 | h1 <;> exact h1.1
      have hq2 : Q₂.eval t ≠ 0 := fun hev =>
        htZ (Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQ₂0).mpr hev)))
      simp only [H, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C]
      have : Q₁.eval t = lam * Q₂.eval t := (div_eq_iff hq2).mp hRt
      linarith
    have hv := vieta_monic_cubic hH.1 hH.2 h.2.2.2.1 h.2.2.2.2.1
      (hroot _ (Or.inl h.1) h.2.2.2.2.2.2.2.2.2.2.2.1)
      (hroot _ (Or.inr (Or.inl h.2.1)) h.2.2.2.2.2.2.2.2.2.2.2.2.1)
      (hroot _ (Or.inr (Or.inr h.2.2.1)) h.2.2.2.2.2.2.2.2.2.2.2.2.2)
    have hc2 : H.coeff 2 = Q₁.coeff 2 - lam * Q₂.coeff 2 := by
      simp [H, Polynomial.coeff_C_mul]
    have hc1 : H.coeff 1 = Q₁.coeff 1 - lam * Q₂.coeff 1 := by
      simp [H, Polynomial.coeff_C_mul]
    simp only [rseq, sseq, useq, dite_eq_left hi]
    exact ⟨by rw [hv.1, hc2], by rw [hv.2, hc1]⟩
  have hv0 := hvieta_at 0 (by omega)
  have hvM := hvieta_at M (by omega)
  have hv2 := hvieta_at (2 * M) h2M_lt
  have he10 : rseq 0 + sseq 0 + useq 0 = (-Q₁.coeff 2) + Q₂.coeff 2 * lams[0]'(by omega) := by
    linarith [hv0.1]
  have he1M : rseq M + sseq M + useq M = (-Q₁.coeff 2) + Q₂.coeff 2 * lams[M]'(by omega) := by
    linarith [hvM.1]
  have he12 : rseq (2 * M) + sseq (2 * M) + useq (2 * M) =
      (-Q₁.coeff 2) + Q₂.coeff 2 * lams[2 * M]'(by omega) := by
    linarith [hv2.1]
  have he20 : rseq 0 * sseq 0 + sseq 0 * useq 0 + useq 0 * rseq 0 =
      Q₁.coeff 1 + (-Q₂.coeff 1) * lams[0]'(by omega) := by
    linarith [hv0.2]
  have he2M : rseq M * sseq M + sseq M * useq M + useq M * rseq M =
      Q₁.coeff 1 + (-Q₂.coeff 1) * lams[M]'(by omega) := by
    linarith [hvM.2]
  have he22 : rseq (2 * M) * sseq (2 * M) + sseq (2 * M) * useq (2 * M) + useq (2 * M) * rseq (2 * M) =
      Q₁.coeff 1 + (-Q₂.coeff 1) * lams[2 * M]'(by omega) := by
    linarith [hv2.2]
  have h0b := hbranch_mem 0 (by omega)
  have hMb := hbranch_mem M (by omega)
  have h2b := hbranch_mem (2 * M) h2M_lt
  have hcast_n : (n : ℝ) ≤ 3 * (D : ℝ) := by
    have : n ≤ 3 * D := by omega
    exact_mod_cast this
  have h2M_cast : ((2 * M : ℕ) : ℝ) = 2 * (M : ℝ) := by push_cast; ring
  have hrMm := hr_lin M (by omega) (by omega)
  have hsMm := hs_lin M (by omega) (by omega)
  have huMm := hu_lin M (by omega) (by omega)
  have hr2m := hr_lin (2 * M) h2M_lt (by omega)
  have hs2m := hs_lin (2 * M) h2M_lt (by omega)
  have hu2m := hu_lin (2 * M) h2M_lt (by omega)
  rw [h2M_cast] at hr2m hs2m hu2m
  have hhr0 : 0 ≤ rseq 0 ∧ rseq 0 ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [rseq]; rw [dite_eq_left (by omega : 0 < K)]; linarith [h0b.2.2.2.2.2.1],
     by dsimp only [rseq]; rw [dite_eq_left (by omega : 0 < K)]; linarith [h0b.2.2.2.2.2.2.1, hcast_n]⟩
  have hhrM : 0 ≤ rseq M ∧ rseq M ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [rseq]; rw [dite_eq_left (by omega : M < K)]; linarith [hMb.2.2.2.2.2.1],
     by dsimp only [rseq]; rw [dite_eq_left (by omega : M < K)]; linarith [hMb.2.2.2.2.2.2.1, hcast_n]⟩
  have hhr2 : 0 ≤ rseq (2 * M) ∧ rseq (2 * M) ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [rseq]; rw [dite_eq_left h2M_lt]; linarith [h2b.2.2.2.2.2.1],
     by dsimp only [rseq]; rw [dite_eq_left h2M_lt]; linarith [h2b.2.2.2.2.2.2.1, hcast_n]⟩
  have hhs0 : 0 ≤ sseq 0 ∧ sseq 0 ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [sseq]; rw [dite_eq_left (by omega : 0 < K)]; linarith [h0b.2.2.2.2.2.2.2.1],
     by dsimp only [sseq]; rw [dite_eq_left (by omega : 0 < K)]; linarith [h0b.2.2.2.2.2.2.2.2.1, hcast_n]⟩
  have hhsM : 0 ≤ sseq M ∧ sseq M ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [sseq]; rw [dite_eq_left (by omega : M < K)]; linarith [hMb.2.2.2.2.2.2.2.1],
     by dsimp only [sseq]; rw [dite_eq_left (by omega : M < K)]; linarith [hMb.2.2.2.2.2.2.2.2.1, hcast_n]⟩
  have hhs2 : 0 ≤ sseq (2 * M) ∧ sseq (2 * M) ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [sseq]; rw [dite_eq_left h2M_lt]; linarith [h2b.2.2.2.2.2.2.2.1],
     by dsimp only [sseq]; rw [dite_eq_left h2M_lt]; linarith [h2b.2.2.2.2.2.2.2.2.1, hcast_n]⟩
  have hhu0 : 0 ≤ useq 0 ∧ useq 0 ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [useq]; rw [dite_eq_left (by omega : 0 < K)]; linarith [h0b.2.2.2.2.2.2.2.2.2.1],
     by dsimp only [useq]; rw [dite_eq_left (by omega : 0 < K)]; linarith [h0b.2.2.2.2.2.2.2.2.2.2.1, hcast_n]⟩
  have hhuM : 0 ≤ useq M ∧ useq M ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [useq]; rw [dite_eq_left (by omega : M < K)]; linarith [hMb.2.2.2.2.2.2.2.2.2.1],
     by dsimp only [useq]; rw [dite_eq_left (by omega : M < K)]; linarith [hMb.2.2.2.2.2.2.2.2.2.2.1, hcast_n]⟩
  have hhu2 : 0 ≤ useq (2 * M) ∧ useq (2 * M) ≤ 3 * (D : ℝ) :=
    ⟨by dsimp only [useq]; rw [dite_eq_left h2M_lt]; linarith [h2b.2.2.2.2.2.2.2.2.2.1],
     by dsimp only [useq]; rw [dite_eq_left h2M_lt]; linarith [h2b.2.2.2.2.2.2.2.2.2.2.1, hcast_n]⟩
  generalize rseq 0 = r₀ at hhr0 hrMm hr2m he10 he20
  generalize rseq M = rM at hhrM hrMm he1M he2M
  generalize rseq (2 * M) = r2 at hhr2 hr2m he12 he22
  generalize sseq 0 = s₀ at hhs0 hsMm hs2m he10 he20
  generalize sseq M = sM at hhsM hsMm he1M he2M
  generalize sseq (2 * M) = s2 at hhs2 hs2m he12 he22
  generalize useq 0 = u₀ at hhu0 huMm hu2m he10 he20
  generalize useq M = uM at hhuM huMm he1M he2M
  generalize useq (2 * M) = u2 at hhu2 hu2m he12 he22
  exact vieta_collinearity_contradiction hD_eq hM_ge
    hhr0 hhrM hhr2 hhs0 hhsM hhs2 hhu0 hhuM hhu2
    hε₁ hε₂ hε₃
    (by rwa [sub_add_eq_sub_sub]) (by rwa [sub_add_eq_sub_sub])
    (by rwa [sub_add_eq_sub_sub]) (by rwa [sub_add_eq_sub_sub])
    (by rwa [sub_add_eq_sub_sub]) (by rwa [sub_add_eq_sub_sub])
    (-Q₁.coeff 2) (Q₂.coeff 2) (Q₁.coeff 1) (-Q₂.coeff 1)
    (lams[0]'(by omega)) (lams[M]'(by omega)) (lams[2 * M]'(by omega))
    he10 he1M he12 he20 he2M he22

theorem HEE.two_coordinate_polynomial_folding.disproof :
    ¬ HEE.two_coordinate_polynomial_folding := by
  intro hfold
  exact two_coordinate_polynomial_folding_at_D 10000000000 rfl
    (hfold 10000000000 (3 * 10000000000 - 1) (by omega) (by omega))
