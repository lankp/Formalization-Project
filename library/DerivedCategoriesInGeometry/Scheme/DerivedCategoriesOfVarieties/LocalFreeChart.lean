/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/LocalFreeChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.LocalSyzygy

/-!
# A module with a local presentation and a free stalk is free near the point

Let `(X, 𝒪_X)` be a ringed space, `x` a point of `X` and `M` an `𝒪_X`-module with a finite
presentation on a neighbourhood of `x`. If the stalk `M_x` is free on a finite basis, then `M` is
free on a neighbourhood of `x`.

## Main results

* `DCAG.SheafOfModules.exists_chart_of_localPresentation`: sections near `x` that lift a basis of
  the stalk, with the matrices that relate them to the generators.
* `DCAG.SheafOfModules.nonempty_over_iso_free_of_localPresentation`: the statement above.
* `DCAG.SheafHomInjective.nonempty_localPresentation_of_isCoherentOn`: a module that is coherent
  near `x` has a local presentation at `x`, if the structure sheaf is coherent.

## References

* [Stacks Project, Tag 0B8J](https://stacks.math.columbia.edu/tag/0B8J)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace SheafOfModules

universe u

namespace DCAG.SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology (X : Type u)) RingCat.{u}}

/-- The germ of a linear combination is the linear combination of the germs. -/
private theorem germ_sum_smul {M : SheafOfModules.{u} R} (x : X) {U : Opens X} (hx : x ∈ U)
    {ι : Type*} (t : Finset ι) (c : ι → ToType (R.obj.obj (op U)))
    (m : ι → ToType (M.val.obj (op U))) :
    germ M x hx (∑ i ∈ t, c i • m i)
      = ∑ i ∈ t, TopCat.Presheaf.germ R.obj U x hx (c i) • germ M x hx (m i) := by
  rw [germ_sum]
  exact Finset.sum_congr rfl fun i _ ↦ germ_smul x hx (c i) (m i)

/-- Restricting a linear combination equation gives the equation with restricted terms. -/
private theorem res_eq_sum_smul (M : SheafOfModules.{u} R) {U V : Opens X} (f : V ⟶ U)
    {ι : Type*} {t : Finset ι} {c : ι → ToType (R.obj.obj (op U))}
    {n : ι → ToType (M.val.obj (op U))} {m : ToType (M.val.obj (op U))}
    (h : m = ∑ i ∈ t, c i • n i) :
    res M f m = ∑ i ∈ t, resR R f (c i) • res M f (n i) := by
  rw [h, res_sum_smul]

/-- The germ of a sum of products is the sum of the products of the germs. -/
private theorem germ_sum_mul (x : X) {U : Opens X} (hx : x ∈ U) {ι : Type*} (t : Finset ι)
    (a b : ι → ToType (R.obj.obj (op U))) :
    TopCat.Presheaf.germ R.obj U x hx (∑ k ∈ t, a k * b k) =
      ∑ k ∈ t, TopCat.Presheaf.germ R.obj U x hx (a k) *
        TopCat.Presheaf.germ R.obj U x hx (b k) := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ map_mul _ _ _

/-- If the stalk at `x` of a module with a local presentation is free, then on a neighbourhood of
`x` sections `s` lift a basis of the stalk, and matrices `A` and `B` express them by the generators
and conversely. -/
private theorem exists_sections_of_localPresentation (M : SheafOfModules.{u} R) (x : X)
    (LP : LocalPresentation M x) {ρ : Type u} [Fintype ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :
    ∃ (U : Opens X) (fU : U ⟶ LP.nhd) (hx : x ∈ U) (s : ρ → ToType (M.val.obj (op U)))
      (A : ρ → LP.Gen → ToType (R.obj.obj (op U))) (B : LP.Gen → ρ → ToType (R.obj.obj (op U))),
      (∀ i, germ M x hx (s i) = bas i) ∧
      (∀ i, s i = ∑ k : LP.Gen, A i k • res M fU (LP.gens k)) ∧
      ∀ k, res M fU (LP.gens k) = ∑ i : ρ, B k i • s i := by
  obtain ⟨U₁, g₁, hxU₁, s₁, hs₁⟩ := exists_sections_germ_eq M x bas LP.nhd LP.mem_nhd
  choose Wa ga hxWa A₀ hA₀ using fun i : ρ ↦ LP.generates g₁ (s₁ i) x hxU₁
  obtain ⟨U₂, g₂₁, hxU₂, hle₂⟩ := exists_nbhd_le' x U₁ hxU₁ Wa hxWa
  have hs₂ : ∀ i, germ M x hxU₂ (res M g₂₁ (s₁ i)) = bas i := fun i ↦
    (germ_res x g₂₁ hxU₂ (s₁ i)).trans (hs₁ i)
  have hA₂ : ∀ i, res M g₂₁ (s₁ i) = ∑ k : LP.Gen,
      resR R (homOfLE (hle₂ i)) (A₀ i k) • res M (g₂₁ ≫ g₁) (LP.gens k) := fun i ↦ by
    have h := res_eq_sum_smul M (homOfLE (hle₂ i) : U₂ ⟶ Wa i) (hA₀ i)
    simp only [res_res] at h
    exact h
  choose Wb gb hxWb B₀ hB₀ using fun k : LP.Gen ↦
    exists_res_eq_sum_of_basis M x hxU₂ (fun i ↦ res M g₂₁ (s₁ i)) bas hs₂
      (res M (g₂₁ ≫ g₁) (LP.gens k))
  obtain ⟨U₃, g₃₂, hxU₃, hle₃⟩ := exists_nbhd_le' x U₂ hxU₂ Wb hxWb
  refine ⟨U₃, g₃₂ ≫ (g₂₁ ≫ g₁), hxU₃, fun i ↦ res M (g₃₂ ≫ g₂₁) (s₁ i),
    fun i k ↦ resR R (g₃₂ ≫ homOfLE (hle₂ i)) (A₀ i k),
    fun k i ↦ resR R (homOfLE (hle₃ k)) (B₀ k i),
    fun i ↦ (germ_res x (g₃₂ ≫ g₂₁) hxU₃ (s₁ i)).trans (hs₁ i), fun i ↦ ?_, fun k ↦ ?_⟩
  · simpa only [res_res, resR_resR] using res_eq_sum_smul M g₃₂ (hA₂ i)
  · have h := res_eq_sum_smul M (homOfLE (hle₃ k) : U₃ ⟶ Wb k) (hB₀ k)
    simp only [res_res] at h
    exact h

/-- In a chart as in `exists_sections_of_localPresentation`, a linear combination of the generators
has in the basis of the stalk the coordinates given by the matrix `B`. -/
private theorem repr_germ_sum_smul_gens (M : SheafOfModules.{u} R) (x : X)
    (LP : LocalPresentation M x) {ρ : Type u} [Fintype ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)))
    {U : Opens X} (fU : U ⟶ LP.nhd) (hx : x ∈ U) (s : ρ → ToType (M.val.obj (op U)))
    (B : LP.Gen → ρ → ToType (R.obj.obj (op U))) (hgs : ∀ i, germ M x hx (s i) = bas i)
    (hB : ∀ k, res M fU (LP.gens k) = ∑ i : ρ, B k i • s i)
    (c : LP.Gen → ToType (R.obj.obj (op U))) (i : ρ) :
    bas.repr (germ M x hx (∑ k : LP.Gen, c k • res M fU (LP.gens k))) i =
      TopCat.Presheaf.germ R.obj U x hx (∑ k : LP.Gen, c k * B k i) := by
  have hgu : ∀ k, germ M x hx (res M fU (LP.gens k)) =
      ∑ i : ρ, TopCat.Presheaf.germ R.obj U x hx (B k i) • bas i := fun k ↦ by
    rw [hB k, germ_sum_smul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hgs i]
  have h : germ M x hx (∑ k : LP.Gen, c k • res M fU (LP.gens k)) =
      ∑ i : ρ, (∑ k : LP.Gen, TopCat.Presheaf.germ R.obj U x hx (c k) *
        TopCat.Presheaf.germ R.obj U x hx (B k i)) • bas i := by
    rw [germ_sum_smul, ← sum_smul_sum_smul]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hgu k]
  rw [h, bas.repr_sum_self, germ_sum_mul]

/-- Finitely many sections of the sheaf of rings with zero germ at `x` vanish on one neighbourhood
of `x`. -/
private lemma exists_forall_resR_eq_zero {x : X} {U : Opens X} (hx : x ∈ U) {ι : Type*} [Finite ι]
    (a : ι → ToType (R.obj.obj (op U)))
    (ha : ∀ i, TopCat.Presheaf.germ R.obj U x hx (a i) = 0) :
    ∃ (V : Opens X) (g : V ⟶ U), x ∈ V ∧ ∀ i, resR R g (a i) = 0 := by
  choose W h hxW hW using fun i ↦ exists_resR_eq_zero x hx (a i) (ha i)
  obtain ⟨V, g, hxV, hle⟩ := exists_nbhd_le' x U hx W hxW
  refine ⟨V, g, hxV, fun i ↦ ?_⟩
  have h₀ := congrArg (resR R (homOfLE (hle i))) (hW i)
  rw [resR_resR, resR_zero] at h₀
  exact h₀

/-- If the stalk at `x` of a module with a local presentation is free, there are on a neighbourhood
of `x` sections `s` that lift a basis of the stalk, and matrices `A` and `B` that express them by
the generators and conversely, with `A * B = 1` and `rel * B = 0`. -/
lemma exists_chart_of_localPresentation (M : SheafOfModules.{u} R) (x : X)
    (LP : LocalPresentation M x)
    {ρ : Type u} [Fintype ρ] [DecidableEq ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :
    ∃ (U : Opens X) (fU : U ⟶ LP.nhd) (_ : x ∈ U)
      (s : ρ → ToType (M.val.obj (op U)))
      (A : ρ → LP.Gen → ToType (R.obj.obj (op U)))
      (B : LP.Gen → ρ → ToType (R.obj.obj (op U))),
      (∀ i, s i = ∑ k : LP.Gen, A i k • res M fU (LP.gens k)) ∧
      (∀ k, res M fU (LP.gens k) = ∑ i : ρ, B k i • s i) ∧
      (∀ i i', ∑ k : LP.Gen, A i k * B k i' = if i = i' then 1 else 0) ∧
      (∀ l i, ∑ k : LP.Gen, resR R fU (LP.rel l k) * B k i = 0) := by
  classical
  obtain ⟨U₃, fU, hxU₃, s, A, B, hgs, hA, hB⟩ := exists_sections_of_localPresentation M x LP bas
  have hrepr := repr_germ_sum_smul_gens M x LP bas fU hxU₃ s B hgs hB
  have hid1 : ∀ i i', TopCat.Presheaf.germ R.obj U₃ x hxU₃ (∑ k : LP.Gen, A i k * B k i') =
      if i = i' then 1 else 0 := fun i i' ↦ by
    rw [← hrepr, ← hA, hgs, bas.repr_self]
    simp [Finsupp.single_apply]
  have hid2 : ∀ (l : LP.Rel) (i : ρ), TopCat.Presheaf.germ R.obj U₃ x hxU₃
      (∑ k : LP.Gen, resR R fU (LP.rel l k) * B k i) = 0 := fun l i ↦ by
    rw [← hrepr, ← res_sum_smul, LP.rel_apply, res_zero, germ_zero, map_zero, Finsupp.zero_apply]
  obtain ⟨U₄, g₄₃, hxU₄, hz⟩ := exists_forall_resR_eq_zero hxU₃ (Sum.elim
    (fun p : ρ × ρ ↦ (∑ k, A p.1 k * B k p.2) - (if p.1 = p.2 then 1 else 0))
    (fun p : LP.Rel × ρ ↦ ∑ k, resR R fU (LP.rel p.1 k) * B k p.2)) (by
      rintro (p | p)
      · rw [Sum.elim_inl, map_sub, hid1]
        split_ifs <;> simp
      · exact hid2 p.1 p.2)
  refine ⟨U₄, g₄₃ ≫ fU, hxU₄, fun i ↦ res M g₄₃ (s i),
    fun i k ↦ resR R g₄₃ (A i k), fun k i ↦ resR R g₄₃ (B k i), ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ by simpa only [res_res] using res_eq_sum_smul M g₄₃ (hA i)
  · exact fun k ↦ by simpa only [res_res] using res_eq_sum_smul M g₄₃ (hB k)
  · intro i i'
    have h0 := hz (Sum.inl (i, i'))
    rw [Sum.elim_inl, resR_sub, resR_sum, sub_eq_zero] at h0
    refine Eq.trans (Finset.sum_congr rfl fun k _ ↦
      (resR_mul R g₄₃ (A i k) (B k i')).symm) (h0.trans ?_)
    by_cases hp : i = i' <;> simp [hp, resR_one, resR_zero]
  · refine fun l i ↦ (Finset.sum_congr rfl fun k _ ↦ ?_).trans
      ((resR_sum ..).symm.trans (hz (Sum.inr (l, i))))
    rw [resR_mul, resR_resR]

/-- A module with a finite presentation near `x` whose stalk at `x` is free on a finite basis is
free on a neighbourhood of `x` ([Stacks, Tag 0B8J] near a point). -/
theorem nonempty_over_iso_free_of_localPresentation (M : SheafOfModules.{u} R) (x : X)
    (LP : LocalPresentation M x) {ρ : Type u} [Finite ρ]
    (bas : Module.Basis ρ (ToType (TopCat.Presheaf.stalk R.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :
    ∃ U : Opens X, x ∈ U ∧ Nonempty (M.over U ≅ free (R := R.over U) ρ) := by
  classical
  cases nonempty_fintype ρ
  obtain ⟨U, fU, hxU, s, A, B, hA, hB, hid1, hid2⟩ := exists_chart_of_localPresentation M x LP bas
  obtain ⟨hinj, hsurj⟩ :=
    inj_and_locally_surj_of_chart M x LP U fU s A B hA hB hid1 hid2
  exact ⟨U, hxU, nonempty_over_iso_free_of_inj_of_surj M s hinj hsurj⟩

end DCAG.SheafOfModules

namespace DCAG.SheafHomInjective

variable {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology (X : Type u)) CommRingCat.{u}}

/-- The generating sections given by an epimorphism from a free module. -/
def generatingSectionsOfEpi {W : Opens X} {ι : Type u}
    {M : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf O).over W)}
    (g : SheafOfModules.free ι ⟶ M) [Epi g] : M.GeneratingSections where
  I := ι
  s := M.freeHomEquiv g
  epi := by
    rw [Equiv.symm_apply_apply]
    infer_instance

/-- The epimorphism given by `generatingSectionsOfEpi g` is `g`. -/
theorem generatingSectionsOfEpi_π {W : Opens X} {ι : Type u}
    {M : SheafOfModules.{u} ((DCAG.SheafOfModules.Tensor.ringSheaf O).over W)}
    (g : SheafOfModules.free ι ⟶ M) [Epi g] : (generatingSectionsOfEpi g).π = g :=
  Equiv.symm_apply_apply _ _

/-- A morphism of modules whose cokernel vanishes on `U` is an epimorphism on `U`. -/
theorem epi_over_of_vanishesOn_cokernel
    {E E' : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} (f : E ⟶ E')
    {U : Opens X} (hf : VanishesOn (cokernel f) U) : Epi (f.over U) := by
  let Q := SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O) U
  have hz : IsZero (cokernel (Q.map f)) :=
    (isZero_over_of_vanishesOn hf).of_iso (PreservesCokernel.iso Q f).symm
  exact Preadditive.epi_of_isZero_cokernel _ hz

/-- If the structure sheaf is coherent, a module that is coherent near `x` has a local presentation
at `x`. -/
theorem nonempty_localPresentation_of_isCoherentOn
    [SheafOfModules.IsCoherent
      (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf O))]
    {A : SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O)} {W : Opens X}
    (hA : DCAG.SheafOfModules.IsCoherentOn A W) {y : X} (hy : y ∈ W) :
    Nonempty (DCAG.SheafOfModules.LocalPresentation A y) := by
  obtain ⟨U₀, hy₀, -, ι, hι, P, i, π, hi, hci, hcπ, hK⟩ := exists_syzygy hA hy
  obtain ⟨U₁, hy₁, hU₁, κ, hκ, ψ, hψ⟩ :=
    exists_epi_free_over_of_isFiniteType (hK U₀ le_rfl).1 hy₀
  have hiU : IsIso (i.over U₁) := by
    have : Epi (i.over U₁) := epi_over_of_vanishesOn_cokernel i (hci.mono hU₁)
    exact isIso_of_mono_of_epi _
  have hπU : Epi (π.over U₁) := epi_over_of_vanishesOn_cokernel π (hcπ.mono hU₁)
  let g : SheafOfModules.free ι ⟶ A.over U₁ :=
    (overFreeIso U₁ ι).inv ≫ inv (i.over U₁) ≫ π.over U₁
  have : Epi g := epi_comp _ _
  let σ := generatingSectionsOfEpi g
  let Q := SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf O) U₁
  let e : (kernel π).over U₁ ≅ kernel σ.π :=
    PreservesKernel.iso Q π ≪≫ (kernelIsIsoComp (inv (i.over U₁)) (π.over U₁)).symm ≪≫
      (kernelIsIsoComp (overFreeIso U₁ ι).inv (inv (i.over U₁) ≫ π.over U₁)).symm ≪≫
      kernelIsoOfEq (generatingSectionsOfEpi_π g).symm
  let τ := generatingSectionsOfEpi ψ
  let pres : (A.over U₁).Presentation :=
    { generators := σ
      relations := SheafOfModules.GeneratingSections.equivOfIso e τ }
  have : pres.IsFinite :=
    { isFiniteType_generators := ⟨hι⟩
      isFiniteType_relations := ⟨hκ⟩ }
  exact ⟨DCAG.SheafOfModules.localPresentationOfPresentation A pres hy₁⟩

end DCAG.SheafHomInjective
