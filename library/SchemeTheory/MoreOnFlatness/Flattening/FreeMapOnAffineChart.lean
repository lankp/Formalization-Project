/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeMapOnAffineChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.MoreOnFlatness.FiniteLocallyFree.StalkOverOpen
public import SchemeTheory.MoreOnFlatness.Flattening.FibreSupportDimension
public import SchemeTheory.MoreOnFlatness.Flattening.StalkIsoSpreadout
public import SchemeTheory.MorphismsOfSchemes.AffineOpenSurjectiveRestriction
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationPullbackRestrict
public import SchemeTheory.PropertiesOfSchemes.StalkFreePullback

/-!
# Maps from free modules on affine charts of the base

## Main results

* `AlgebraicGeometry.exists_affineOpen_freeMap_isIso_surjective`: let `q : Z ⟶ T` be flat, affine
  and locally of finite presentation with irreducible fibres, and `M` a module of finite type on `Z`
  that is locally free on an open that surjects onto `T`. Every point of `T` has an affine open
  neighbourhood `A` with a map from a finite free module to `M` over `A` that is an isomorphism on
  an open that surjects onto `A`.

## References

* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
-/

@[expose] public noncomputable section

open CategoryTheory Limits TopologicalSpace

universe u v₁ u₁

namespace AlgebraicGeometry

/-- The generating sections given by an isomorphism with a free module define an isomorphism. -/
private theorem isIso_freeGeneratingSections_ofEpi_inv
    {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
    [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    {M : SheafOfModules.{u} R} (I : Type u) (e : M ≅ SheafOfModules.free I) :
    IsIso ((SheafOfModules.free.generatingSections I).ofEpi e.inv).π := by
  rw [SheafOfModules.GeneratingSections.ofEpi_π, SheafOfModules.free.generatingSections_π]
  dsimp [SheafOfModules.free.generatingSections]
  change IsIso (𝟙 (SheafOfModules.free I) ≫ e.inv)
  simpa only [Category.id_comp] using e.isIso_inv

/-- If the restriction of a homomorphism to an open is an isomorphism, then so is that of its
composites with isomorphisms. -/
private theorem isIso_pullback_map_conj {Y : Scheme.{u}} {G₁ G₂ M₁ M₂ : Y.Modules}
    (e₁ : G₁ ≅ G₂) (α : G₂ ⟶ M₁) (e₂ : M₁ ≅ M₂) (W : Y.Opens)
    (h : IsIso ((Scheme.Modules.pullback W.ι).map α)) :
    IsIso ((Scheme.Modules.pullback W.ι).map (e₁.hom ≫ α ≫ e₂.hom)) := by
  have := h
  rw [Functor.map_comp, Functor.map_comp]
  infer_instance

/-- Let `j : Y' ⟶ Y` be an open immersion and `α` a map from a finite free module to `N`.  It gives
a map from a finite free module to the restriction of `N` to `Y'` that is an isomorphism over every
open over which `α` is. -/
private theorem exists_freeMap_pullback {Y Y' : Scheme.{u}} (j : Y' ⟶ Y) [IsOpenImmersion j]
    {r : ℕ} {N : Y.Modules}
    (α : (∐ fun _ : Fin r => SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ⟶ N)
    {N' : Y'.Modules} (ec : (Scheme.Modules.pullback j).obj N ≅ N') :
    ∃ β : (∐ fun _ : Fin r => SheafOfModules.unit Y'.ringCatSheaf : Y'.Modules) ⟶ N',
      ∀ W : Y'.Opens, IsIso ((Scheme.Modules.pullback (W.ι ≫ j)).map α) →
        IsIso ((Scheme.Modules.pullback W.ι).map β) := by
  let P := Scheme.Modules.pullback j
  let eu : P.obj (SheafOfModules.unit Y.ringCatSheaf) ≅
      SheafOfModules.unit Y'.ringCatSheaf :=
    ((Scheme.Modules.restrictFunctorIsoPullback j).app _).symm ≪≫
      Scheme.Modules.restrictUnitIso j
  let ef : P.obj (∐ fun _ : Fin r => SheafOfModules.unit Y.ringCatSheaf : Y.Modules) ≅
      (∐ fun _ : Fin r => SheafOfModules.unit Y'.ringCatSheaf : Y'.Modules) :=
    PreservesCoproduct.iso P _ ≪≫ Sigma.mapIso fun _ ↦ eu
  refine ⟨ef.inv ≫ P.map α ≫ ec.hom, fun W hW ↦ ?_⟩
  exact isIso_pullback_map_conj ef.symm (P.map α) ec W
    ((NatIso.isIso_map_iff (Scheme.Modules.pullbackComp W.ι j) α).mpr hW)

/-- Let `M` be a quasi-coherent module of finite type that is isomorphic to a finite free module on
a neighbourhood of `z`, and `B` an affine open that contains `z`.  Some map from a finite free
module to the restriction of `M` to `B` is an isomorphism on a neighbourhood of `z`. -/
private theorem exists_freeMap_isIso_near {Z : Scheme.{u}} (M : Z.Modules) [M.IsQuasicoherent]
    [M.IsFiniteType] {O : Z.Opens} {n : ℕ}
    (e : M.over O ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))) (B : Z.Opens) [IsAffine B.toScheme]
    (z : B.toScheme) (hz : B.ι z ∈ O) :
    ∃ (r : ℕ) (α : (∐ fun _ : Fin r => SheafOfModules.unit B.toScheme.ringCatSheaf :
        B.toScheme.Modules) ⟶ (Scheme.Modules.pullback B.ι).obj M) (W : B.toScheme.Opens),
      z ∈ W ∧ IsIso ((Scheme.Modules.pullback W.ι).map α) := by
  obtain ⟨hfree, hfin, V, hzV, hV⟩ := free_stalk_finitePresentation_of_generatingSections M O
    ((SheafOfModules.free.generatingSections (ULift.{u} (Fin n))).ofEpi e.inv)
    (isIso_freeGeneratingSections_ofEpi_inv _ e)
    (inferInstanceAs (Finite (ULift.{u} (Fin n)))) (B.ι z) hz
  have : ((Scheme.Modules.pullback B.ι).obj M).IsFiniteType :=
    SheafOfModules.pullback_isFiniteType B.ι.toLRSHom.toShHom M
  obtain ⟨r, α, hα⟩ := exists_freeMap_isIso_residueField ((Scheme.Modules.pullback B.ι).obj M) z
  obtain ⟨hGfree, hGfin⟩ :=
    DCAG.StalkFreeBridge.freeAndFinite_stalk_coproductUnit (X := B.toScheme) r z
  have := DCAG.SheafOfModules.isFiniteType_of_iso.{u}
    (DCAG.StalkFreeBridge.coproductUnitIsoFree (X := B.toScheme) r).symm
  obtain ⟨W, hzW, hW⟩ := @exists_isIso_pullback_open_of_stalk_isIso_on_open _ _ _ this α
    (B.ι ⁻¹ᵁ V) (DCAG.Modules.isFinitePresentation_pullback_on_preimage B.ι M V hV) z hzV
    (isIso_stalk_of_isIso_residuePullback α z hGfree hGfin
      (DCAG.StalkFreeBridge.free_stalk_pullback B.ι M z hfree)
      (DCAG.StalkFreeBridge.finite_stalk_pullback B.ι M z hfin) hα)
  exact ⟨r, α, W, hzW, hW⟩

/-- Let a map from a finite free module to the restriction of `M` to `B` be an isomorphism on `W`.
For every open `A ≤ B` there is a map from a finite free module to the restriction of `M` to `A`
that is an isomorphism on `W ∩ A`. -/
private theorem exists_freeMap_restrict {Z : Scheme.{u}} (M : Z.Modules) {A B : Z.Opens}
    (hAB : A ≤ B) {r : ℕ} (α : (∐ fun _ : Fin r => SheafOfModules.unit B.toScheme.ringCatSheaf :
      B.toScheme.Modules) ⟶ (Scheme.Modules.pullback B.ι).obj M) (W : B.toScheme.Opens)
    (hW : IsIso ((Scheme.Modules.pullback W.ι).map α)) :
    ∃ β : (∐ fun _ : Fin r => SheafOfModules.unit A.toScheme.ringCatSheaf :
      A.toScheme.Modules) ⟶ (Scheme.Modules.pullback A.ι).obj M,
      IsIso ((Scheme.Modules.pullback (A.ι ⁻¹ᵁ (W.ι ≫ B.ι).opensRange).ι).map β) := by
  have hj : Z.homOfLE hAB ≫ B.ι = A.ι := Z.homOfLE_ι hAB
  obtain ⟨β, hβ⟩ := exists_freeMap_pullback (Z.homOfLE hAB) α
    ((Scheme.Modules.pullbackComp (Z.homOfLE hAB) B.ι).app M ≪≫
      (Scheme.Modules.pullbackCongr hj).app M)
  refine ⟨β, hβ _ (isIso_pullback_map_of_range_le α W hW _ ?_)⟩
  rintro _ ⟨w, rfl⟩
  obtain ⟨v, hv⟩ := w.2
  have h : W.ι v = Z.homOfLE hAB w.1 := B.ι.isOpenEmbedding.injective (by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hj]
    exact hv)
  change Z.homOfLE hAB w.1 ∈ W
  exact h ▸ v.2

/-- Let `q : Z ⟶ T` be flat, affine and locally of finite presentation with irreducible fibres, and
`M` a quasi-coherent module of finite type on `Z` that is free of finite rank near every point of an
open `V` that surjects onto `T`.  Every point of `T` has an affine open neighbourhood `A` with a map
from a finite free module to the restriction of `M` to the inverse image of `A` that is an
isomorphism on an open that surjects onto `A`. -/
theorem exists_affineOpen_freeMap_isIso_surjective {Z T : Scheme.{u}} (q : Z ⟶ T)
    [IsAffineHom q] [Flat q] [LocallyOfFinitePresentation q]
    [∀ s : T, IrreducibleSpace (q.fiber s)]
    (M : Z.Modules) [M.IsQuasicoherent] [M.IsFiniteType] (V : Z.Opens)
    (hVfree : ∀ z : Z, z ∈ V → ∃ (W : Z.Opens) (n : ℕ), z ∈ W ∧ W ≤ V ∧
      Nonempty (M.over W ≅ SheafOfModules.free.{u} (ULift.{u} (Fin n))))
    (hVsurj : Function.Surjective (V.ι ≫ q).base) (t : T) :
    ∃ (A : T.Opens) (_ : t ∈ A) (_ : IsAffineOpen A) (r : ℕ)
      (β : (∐ fun _ : Fin r => SheafOfModules.unit (q ⁻¹ᵁ A).toScheme.ringCatSheaf :
          (q ⁻¹ᵁ A).toScheme.Modules) ⟶
        (Scheme.Modules.pullback (q ⁻¹ᵁ A).ι).obj M)
      (W₂ : (q ⁻¹ᵁ A).toScheme.Opens),
      Function.Surjective (W₂.ι ≫ (q ∣_ A)).base ∧
        IsIso ((Scheme.Modules.pullback W₂.ι).map β) := by
  let z : Z := q.fiberι t (genericPoint (q.fiber t))
  have hqz : q z = t := (q.range_fiberι t).le ⟨genericPoint (q.fiber t), rfl⟩
  obtain ⟨O, n, hzO, -, ⟨e⟩⟩ := hVfree z (genericPoint_mem_open_of_surjective_on_base q V hVsurj t)
  obtain ⟨A₀, hA₀, htA₀, -⟩ := exists_isAffineOpen_mem_and_subset (Opens.mem_top t)
  have hzA₀ : q z ∈ A₀ := hqz ▸ htA₀
  have : IsAffine (q ⁻¹ᵁ A₀).toScheme := hA₀.preimage q
  obtain ⟨r, α, W, hzW, hW⟩ := exists_freeMap_isIso_near M e (q ⁻¹ᵁ A₀) ⟨z, hzA₀⟩ hzO
  obtain ⟨A, htA, hAA₀, hA, hAs⟩ := DCAG.Morphisms.exists_affineOpen_le_surjective_on_restriction
    q q.isOpenMap (W.ι ≫ (q ⁻¹ᵁ A₀).ι).opensRange z ⟨⟨⟨z, hzA₀⟩, hzW⟩, rfl⟩ A₀ hzA₀
  obtain ⟨β, hβ⟩ := exists_freeMap_restrict M (q.preimage_mono hAA₀) α W hW
  exact ⟨A, hqz ▸ htA, hA, r, β, _, hAs, hβ⟩

end AlgebraicGeometry
