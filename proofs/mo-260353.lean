import OMAStatements.S_mo_260353

-- Problem: A certain non-clean ring
-- Upstream: formal-conjectures statements/mo-260353.lean:0 (declaration OMA.S_mo_260353.main)
-- Credit: @oddscope11

namespace K260353
open LinearMap

variable {S M : Type*} [Ring S] [AddCommGroup M] [Module S M]

lemma exists_fitting (f : Module.End S M) (N : Submodule S M) [IsNoetherian S N] [IsArtinian S N]
    (hN : ∀ m, f (f m) - f m ∈ N) (hfN : ∀ m ∈ N, f m ∈ N) :
    ∃ k : ℕ, (∀ z, (f ^ (k+1)) z = 0 → (f ^ k) z = 0) ∧
      (∀ z, ∃ y, (f ^ k) z = (f ^ (k+1)) y) := by
  let g : Module.End S N := f.restrict hfN
  have hg : ∀ (n : ℕ) (x : N), ((g ^ n) x : M) = (f ^ n) x := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih =>
      intro x
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ, Module.End.mul_apply]
      rfl
  obtain ⟨j0, hj0⟩ := Filter.eventually_atTop.1 (LinearMap.eventually_isCompl_ker_pow_range_pow g)
  obtain ⟨j, hj2, hj⟩ : ∃ j, 2 ≤ j ∧ IsCompl (LinearMap.ker (g ^ j)) (LinearMap.range (g ^ j)) :=
    ⟨max j0 2, le_max_right _ _, hj0 _ (le_max_left _ _)⟩
  have key : ∀ z, (f ^ (j+1)) z = (f ^ (j+2)) z - (f ^ j) (f (f z) - f z) := by
    intro z
    rw [map_sub, ← Module.End.mul_apply, ← Module.End.mul_apply, ← Module.End.mul_apply]
    have e1 : f ^ j * f * f = f ^ (j+2) := by rw [pow_add, pow_two, mul_assoc]
    have e2 : f ^ j * f = f ^ (j+1) := (pow_succ f j).symm
    rw [mul_assoc] at e1
    simp only [Module.End.mul_apply] at *
    have e1' := congrArg (fun h : Module.End S M => h z) e1
    have e2' := congrArg (fun h : Module.End S M => h z) e2
    simp only [Module.End.mul_apply] at e1' e2'
    rw [e1', e2']
    abel
  refine ⟨j+1, ?_, ?_⟩
  · intro z hz
    have hw := key z
    have hz' : (f ^ (j+2)) z = 0 := hz
    rw [hz', zero_sub] at hw
    let n : N := ⟨f (f z) - f z, hN z⟩
    let w : N := -(g ^ j) n
    have hwz : (w : M) = (f ^ (j+1)) z := by
      rw [hw]
      change ((-(g ^ j) n : N) : M) = _
      rw [Submodule.coe_neg, hg]
    have hfw : g w = 0 := by
      apply Subtype.ext
      change f (w : M) = 0
      rw [hwz, ← Module.End.mul_apply, ← pow_succ']
      exact hz
    have hk : w ∈ LinearMap.ker (g ^ j) := by
      rw [LinearMap.mem_ker]
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [pow_succ, Module.End.mul_apply, hfw, map_zero]
    have hr : w ∈ LinearMap.range (g ^ j) := ⟨-n, by simp [w]⟩
    have : w = 0 := by
      have := hj.disjoint.le_bot (Submodule.mem_inf.2 ⟨hk, hr⟩)
      simpa using this
    rw [← hwz, this]
    rfl
  · intro z
    let n : N := ⟨f (f z) - f z, hN z⟩
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ LinearMap.ker (g ^ j), ∃ b ∈ LinearMap.range (g ^ j),
        a + b = n := Submodule.mem_sup.1 (hj.sup_eq_top ▸ Submodule.mem_top)
    obtain ⟨c, rfl⟩ := hb
    have h1 : (f ^ j) (f (f z) - f z) = (f ^ (j+2)) ((f ^ (j-2)) c) := by
      have : (g ^ j) n = (g ^ j) ((g ^ j) c) := by
        rw [← hab, map_add, LinearMap.mem_ker.1 ha, zero_add]
      have h2 := congrArg (fun x : N => (x : M)) this
      simp only [hg] at h2
      change (f ^ j) (f (f z) - f z) = _ at h2
      rw [h2, ← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_add, ← pow_add]
      congr 2
      omega
    refine ⟨z - (f ^ (j-2)) c, ?_⟩
    rw [key z, h1, map_sub]

theorem clean_of (f : Module.End S M) (N : Submodule S M) [IsNoetherian S N] [IsArtinian S N]
    (hN : ∀ m, f (f m) - f m ∈ N) (hfN : ∀ m ∈ N, f m ∈ N) :
    ∃ u e : Module.End S M, IsUnit u ∧ e * e = e ∧ f = u + e := by
  obtain ⟨k, hk, hr⟩ := exists_fitting f N hN hfN
  have hk' : ∀ i z, (f ^ (k+i)) z = 0 → (f ^ k) z = 0 := by
    intro i
    induction i with
    | zero => intro z h; exact h
    | succ i ih =>
      intro z h
      apply ih
      have h1 : (f ^ (k+1)) ((f ^ i) z) = 0 := by
        rw [← Module.End.mul_apply, ← pow_add]
        rw [show k + 1 + i = k + (i + 1) by omega]; exact h
      have h2 := hk _ h1
      rwa [← Module.End.mul_apply, ← pow_add] at h2
  have hr' : ∀ i z, ∃ y, (f ^ k) z = (f ^ (k+i)) y := by
    intro i
    induction i with
    | zero => intro z; exact ⟨z, rfl⟩
    | succ i ih =>
      intro z
      obtain ⟨y, hy⟩ := ih z
      obtain ⟨x, hx⟩ := hr y
      refine ⟨x, ?_⟩
      rw [hy, add_comm k i, pow_add, Module.End.mul_apply, hx, ← Module.End.mul_apply, ← pow_add]
      congr 2
      omega
  let A := LinearMap.ker (f ^ k)
  let B := LinearMap.range (f ^ k)
  have hc : IsCompl A B := by
    constructor
    · rw [Submodule.disjoint_def]
      rintro x hx ⟨z, rfl⟩
      apply hk' k z
      rw [pow_add, Module.End.mul_apply]
      exact hx
    · rw [codisjoint_iff, Submodule.eq_top_iff']
      intro m
      obtain ⟨y, hy⟩ := hr' k m
      refine Submodule.mem_sup.2 ⟨m - (f ^ k) y, ?_, (f ^ k) y, ⟨y, rfl⟩, by abel⟩
      rw [LinearMap.mem_ker, map_sub, hy, pow_add, Module.End.mul_apply, sub_self]
  have hdec : ∀ m, ∃ a ∈ A, ∃ b ∈ B, a + b = m := fun m =>
    Submodule.mem_sup.1 (hc.sup_eq_top ▸ Submodule.mem_top)
  let e : Module.End S M := A.projection B hc
  have eA : ∀ a ∈ A, e a = a := fun a ha => Submodule.projection_apply_of_mem_left hc ha
  have eB : ∀ b ∈ B, e b = 0 := fun b hb => Submodule.projection_apply_of_mem_right hc hb
  have fk : ∀ z, f ((f ^ k) z) = (f ^ k) (f z) := by
    intro z
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', pow_succ]
  have fA : ∀ a ∈ A, f a ∈ A := by
    intro a ha
    rw [LinearMap.mem_ker, ← fk, LinearMap.mem_ker.1 ha, map_zero]
  have fB : ∀ b ∈ B, f b ∈ B := by
    rintro b ⟨z, rfl⟩
    exact ⟨f z, (fk z).symm⟩
  refine ⟨f - e, e, ?_, ?_, by abel⟩
  · rw [Module.End.isUnit_iff]
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro m hm
      obtain ⟨a, ha, b, hb, rfl⟩ := hdec m
      rw [LinearMap.sub_apply, map_add, map_add, eA a ha, eB b hb, add_zero] at hm
      have h1 : (f a - a) + f b = 0 := by rw [← hm]; abel
      have hfa : f a - a ∈ A := A.sub_mem (fA a ha) ha
      have hfb := fB b hb
      have h2 : f b = 0 := by
        have : f b = -(f a - a) := by rw [eq_neg_iff_add_eq_zero, add_comm]; exact h1
        have hA : f b ∈ A := this ▸ A.neg_mem hfa
        have := hc.disjoint.le_bot (Submodule.mem_inf.2 ⟨hA, hfb⟩)
        simpa using this
      have h3 : f a = a := by rw [h2, add_zero] at h1; exact sub_eq_zero.1 h1
      have h4 : ∀ i, (f ^ i) a = a := by
        intro i
        induction i with
        | zero => rfl
        | succ i ih => rw [pow_succ, Module.End.mul_apply, h3, ih]
      have ha0 : a = 0 := by rw [← h4 k]; exact LinearMap.mem_ker.1 ha
      obtain ⟨z, rfl⟩ := hb
      have hb0 : (f ^ k) z = 0 := by
        apply hk
        rw [pow_succ', Module.End.mul_apply]; exact h2
      rw [ha0, hb0, add_zero]
    · intro m
      obtain ⟨a, ha, b, ⟨z, rfl⟩, rfl⟩ := hdec m
      obtain ⟨y, hy⟩ := hr z
      have hsumA : ∀ i, (f ^ i) a ∈ A := by
        intro i
        induction i with
        | zero => exact ha
        | succ i ih => rw [pow_succ', Module.End.mul_apply]; exact fA _ ih
      let s : M := ∑ i ∈ Finset.range k, (f ^ i) a
      have hs : s ∈ A := A.sum_mem fun i _ => hsumA i
      have hfs : f s - s = -a := by
        have : f s = ∑ i ∈ Finset.range k, (f ^ (i+1)) a := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [pow_succ', Module.End.mul_apply]
        rw [this, ← Finset.sum_sub_distrib, Finset.sum_range_sub (fun i => (f ^ i) a)]
        rw [LinearMap.mem_ker.1 ha, zero_sub]
        rfl
      refine ⟨-s + (f ^ k) y, ?_⟩
      rw [LinearMap.sub_apply, map_add, map_add, eB _ ⟨y, rfl⟩, map_neg, map_neg, eA s hs]
      have : f ((f ^ k) y) = (f ^ k) z := by rw [hy, pow_succ', Module.End.mul_apply]
      rw [this]
      have : -f s = a - s := by rw [sub_eq_iff_eq_add] at hfs; rw [hfs]; abel
      rw [this]; abel
  · ext m
    rw [Module.End.mul_apply]
    exact eA _ (Submodule.projection_apply_mem hc m)

/-- An element of the left socle generates a Noetherian and Artinian left ideal. -/
lemma span_fin {S : Type*} [Ring S] (t : S) (ht : t ∈ sSup {I : Ideal S | IsAtom I}) :
    IsNoetherian S (Ideal.span {t}) ∧ IsArtinian S (Ideal.span {t}) := by
  have h1 : IsSemisimpleModule S ↥(⨆ I ∈ {I : Ideal S | IsAtom I}, I) :=
    isSemisimpleModule_biSup_of_isSemisimpleModule_submodule fun I hI => by
      have : IsSimpleModule S I := isSimpleModule_iff_isAtom.2 hI
      infer_instance
  rw [← sSup_eq_iSup] at h1
  have hle : Ideal.span {t} ≤ sSup {I : Ideal S | IsAtom I} :=
    (Ideal.span_singleton_le_iff_mem _).2 ht
  have h2 : IsSemisimpleModule S ↥(Ideal.span {t}) := 
    IsSemisimpleModule.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h3 : Module.Finite S ↥(Ideal.span {t}) :=
    Module.Finite.iff_fg.2 ⟨{t}, by simp [Ideal.span]⟩
  exact ⟨inferInstance, inferInstance⟩

theorem clean_ring {S : Type*} [Ring S] (y : S)
    (ht : y * y - y ∈ sSup {I : Ideal S | IsAtom I}) :
    ∃ u e : S, IsUnit u ∧ e * e = e ∧ y = u + e := by
  let t := y * y - y
  obtain ⟨i1, i2⟩ := span_fin t ht
  let φ := RingEquiv.moduleEndSelf S
  let f : Module.End S S := φ (MulOpposite.op y)
  have hf : ∀ m, f m = m * y := fun m => rfl
  have hc : t * y = y * t := by simp only [t]; noncomm_ring
  obtain ⟨u, e, hu, he, hfe⟩ := clean_of f (Ideal.span {t})
    (by
      intro m
      rw [hf, hf]
      refine Ideal.mem_span_singleton'.2 ⟨m, ?_⟩
      simp only [t]; noncomm_ring)
    (by
      intro m hm
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hm
      rw [hf]
      refine Ideal.mem_span_singleton'.2 ⟨a * y, ?_⟩
      rw [mul_assoc, mul_assoc, hc])
  refine ⟨(φ.symm u).unop, (φ.symm e).unop, ?_, ?_, ?_⟩
  · exact (hu.map φ.symm.toRingHom).unop
  · rw [← MulOpposite.unop_mul, ← map_mul, he]
  · rw [← MulOpposite.unop_add, ← map_add, ← hfe]
    simp [f]

universe u
theorem key : ¬ (∃ (R : Type u) (s : Ring R),
      letI : Ring R := s
      (∃ x y : R, x * y ≠ y * x) ∧
      (¬ ∀ x : R, ∃ u e : R, IsUnit u ∧ e * e = e ∧ x = u + e) ∧
      (∀ x : R, MulOpposite.op (x * x - x) ∈
        sSup {I : Ideal Rᵐᵒᵖ | IsAtom I})) := by
  rintro ⟨R, s, -, hn, h⟩
  apply hn
  intro x
  have hx := h x
  rw [MulOpposite.op_sub, MulOpposite.op_mul] at hx
  obtain ⟨u, e, hu, he, hxe⟩ := clean_ring (MulOpposite.op x) hx
  refine ⟨u.unop, e.unop, hu.unop, ?_, ?_⟩
  · rw [← MulOpposite.unop_mul, he]
  · rw [← MulOpposite.unop_add, ← hxe, MulOpposite.unop_op]

end K260353

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_260353.main) := K260353.key
