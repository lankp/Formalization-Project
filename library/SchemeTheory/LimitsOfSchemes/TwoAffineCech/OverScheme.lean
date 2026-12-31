/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/OverScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.TwoAffineCech.OpenLocus
public import SchemeTheory.Descent.VectorBundleCodimensionOne
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.ZeroSchemeIdeal
public import SchemeTheory.LimitsOfSchemes.FGSubalgebraBaseChange
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence

/-!
# Cohomology and base change for invertible modules on a family of two-affine schemes

Let `k` be a field and `X` a proper `k`-scheme covered by two affine opens. For a `k`-scheme `T` and
an invertible module `L` on `X_T = X ×_k T`, the locus of points `t ∈ T` at which `H¹(X_t, L_t) = 0`
and `dim H⁰(X_t, L_t) = r` is open, and the fibre Euler characteristic
`t ↦ dim H⁰(X_t, L_t) - dim H¹(X_t, L_t)` is locally constant.

## Main results

* `DCAG.TwoAffineCech.isOpen_setOf_fibreCohomology_of_isPullback`.
* `DCAG.TwoAffineCech.isLocallyConstant_fibreEuler_of_isPullback`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open DCAG.FibreCohomology

universe u

namespace DCAG.TwoAffineCech

variable {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) [IsProper fX]
  (U : Cover.{u} → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))

/-- A module that satisfies `IsInvertibleModule` is invertible. -/
theorem isInvertible_of_isInvertibleModule {Y : Scheme.{u}} (M : Y.Modules)
    [h : DCAG.Ample.IsInvertibleModule Y M] :
    DCAG.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M := h

/-! ### The affine case over a finitely generated algebra -/

section FG

variable {A : Type u} [CommRing A] [Algebra k A]

omit [IsProper fX] in
/-- The base change to `A`, as a base change of that to a subalgebra. -/
private theorem isPullback_baseChange_val (A' : Subalgebra k A)
    (p : pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX)
    (hp₁ : p ≫ pullback.fst _ _ = pullback.fst _ _ ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom))
    (hp₂ : p ≫ pullback.snd _ _ = pullback.snd _ _) :
    IsPullback p (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX)
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX)
      (Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom)) := by
  have hcomp : Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A')) =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
    (Spec.map_comp _ _).symm
  refine IsPullback.of_right ?_ hp₁ (IsPullback.of_hasPullback _ _).flip
  rw [hp₂, hcomp]
  exact (IsPullback.of_hasPullback _ _).flip

include hU hUaff in
/-- An invertible module on `X_A` comes, with its fibre cohomology, from a flat coherent module on a
proper scheme over a Noetherian ring that is covered by two affine opens. -/
private theorem exists_noetherian_model
    (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
    [DCAG.Ample.IsInvertibleModule _ L] :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsNoetherianRing B) (Z : Scheme.{u})
      (fZ : Z ⟶ Spec (.of B)) (_ : IsProper fZ) (M : Z.Modules) (_ : M.IsCoherent)
      (V : Cover.{u} → Z.Opens) (g : Spec (.of A) ⟶ Spec (.of B)),
      (⊤ : Z.Opens) = ⨆ i, V i ∧ (∀ i, IsAffineOpen (V i)) ∧ IsFlatOver fZ.toLRSHom.toShHom M ∧
      ∀ (x : Spec (.of A)) (n : ℕ),
        Module.finrank ((Spec (.of A)).residueField x)
          (fibreCohomology (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX)
            L x n) =
          Module.finrank ((Spec (.of B)).residueField (g x)) (fibreCohomology fZ M (g x) n) := by
  have : CompactSpace X := ⟨QuasiCompact.isCompact_preimage (f := fX) _ isOpen_univ isCompact_univ⟩
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  obtain ⟨A', hA', M, hM, p, hp₁, hp₂, ⟨e⟩⟩ :=
    DCAG.FGSubalgebraLimit.exists_fg_subalgebra_isInvertible_pullback_iso X fX L
      (isInvertible_of_isInvertibleModule L)
  let fZ := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX
  let q := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX
  have hsq : IsPullback fZ q _ fX := IsPullback.of_hasPullback _ _
  have : IsProper fZ := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : Flat fZ := MorphismProperty.of_isPullback hsq.flip inferInstance
  have : IsAffineHom q := MorphismProperty.of_isPullback hsq (isAffineHom_of_isAffine _)
  have : Algebra.FiniteType k A' := (Subalgebra.fg_iff_finiteType _).1 hA'
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing k A'
  have := LocallyOfFiniteType.isLocallyNoetherian fZ
  have := @DCAG.Divisors.isFinitePresentation_of_isInvertible _ M hM
  have : M.IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation M inferInstance
  have := (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  have := (DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry M).mp
    (@DCAG.Divisors.isFiniteLocallyFree_of_isInvertible _ M hM)
  have := DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  exact ⟨A', inferInstance, inferInstance, _, fZ, inferInstance, M, inferInstance,
    fun i ↦ q ⁻¹ᵁ U i, Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom),
    by rw [← Scheme.Hom.preimage_iSup, ← hU, Scheme.Hom.preimage_top],
    fun i ↦ (hUaff i).preimage q,
    AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree fZ M,
    finrank_fibreCohomology_eq_of_isPullback fZ M p _ _
      (isPullback_baseChange_val fX A' p hp₁ hp₂) L e⟩

include hU hUaff in
/-- For a `k`-algebra `A`, the locus in `Spec A` where the fibres of an invertible module on `X_A`
have vanishing `H¹` and `r`-dimensional `H⁰` is open. -/
theorem isOpen_setOf_fibreCohomology_affine
    (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
    [DCAG.Ample.IsInvertibleModule _ L] (r : ℕ) :
    IsOpen {x : Spec (.of A) |
      Module.finrank ((Spec (.of A)).residueField x)
          (fibreCohomology (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX) L x 1)
        = 0 ∧
      Module.finrank ((Spec (.of A)).residueField x)
          (fibreCohomology (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX) L x 0)
        = r} := by
  obtain ⟨B, _, _, Z, fZ, _, M, _, V, g, hV, hV', hM, h⟩ := exists_noetherian_model fX U hU hUaff L
  have := (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  simp only [h]
  exact (isOpen_setOf_fibreCohomology fZ V M hV hV' hM r).preimage g.continuous

include hU hUaff in
/-- For a `k`-algebra `A`, the fibre Euler characteristic of an invertible module on `X_A` is
locally constant. -/
@[ega "III 7.9.4" "special case"]
theorem isLocallyConstant_fibreEuler_affine
    (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
    [DCAG.Ample.IsInvertibleModule _ L] :
    IsLocallyConstant fun x : Spec (.of A) ↦
      (Module.finrank ((Spec (.of A)).residueField x)
          (fibreCohomology (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX) L x 0)
        : ℤ) -
      Module.finrank ((Spec (.of A)).residueField x)
          (fibreCohomology (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX)
            L x 1) := by
  obtain ⟨B, _, _, Z, fZ, _, M, _, V, g, hV, hV', hM, h⟩ := exists_noetherian_model fX U hU hUaff L
  have := (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent M).1
  simp only [h]
  exact (isLocallyConstant_fibreCohomology_euler fZ V M hV hV' hM).comp_continuous g.continuous

end FG

/-! ### An arbitrary base -/

section General

variable {T XT : Scheme.{u}} (a : T ⟶ Spec (.of k)) (gT : XT ⟶ X) (fT : XT ⟶ T)
  (hT : IsPullback gT fT fX a) (L : XT.Modules) [DCAG.Ample.IsInvertibleModule XT L]

include hT in
/-- The base change `fT : XT ⟶ T` of the proper morphism `fX` along `a : T ⟶ Spec k` is proper. -/
theorem isProper_of_isPullback : IsProper fT := MorphismProperty.of_isPullback hT inferInstance

omit [IsProper fX] in
include hT in
/-- Every point of `T` lies in the image of an open immersion from an affine scheme, with the base
change of the family to it. -/
theorem exists_affineChart (x : T) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (ι : Spec (.of R) ⟶ T)
      (_ : IsOpenImmersion ι) (y : Spec (.of R))
      (q : pullback (Spec.map (CommRingCat.ofHom (algebraMap k R))) fX ⟶ XT),
      ι y = x ∧ IsPullback q (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) fX)
        fT ι := by
  obtain ⟨R', ι, hι, y, hy⟩ := Scheme.exists_Spec_apply_eq x
  let R : Type u := R'
  let ι' : Spec (.of R) ⟶ T := ι
  let φ : CommRingCat.of k ⟶ CommRingCat.of R := Spec.preimage (ι' ≫ a)
  let : Algebra k R := φ.hom.toAlgebra
  have hmap : Spec.map (CommRingCat.ofHom (algebraMap k R)) = ι' ≫ a := by
    change Spec.map (CommRingCat.ofHom φ.hom) = _
    rw [CommRingCat.ofHom_hom, Spec.map_preimage]
  let q := hT.lift (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k R))) fX)
    (pullback.fst _ fX ≫ ι') (by rw [← pullback.condition, hmap, Category.assoc])
  refine ⟨R, inferInstance, this, ι', hι, y, q, hy, ?_⟩
  have hbig : IsPullback (q ≫ gT)
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) fX) fX (ι' ≫ a) := by
    rw [hT.lift_fst, ← hmap]
    exact (IsPullback.of_hasPullback _ _).flip
  exact IsPullback.of_right hbig (hT.lift_snd _ _ _) hT

include hU hUaff hT in
/-- The fibre locus with vanishing `H¹` and `r`-dimensional `H⁰` is open, for an invertible module
on any base change of `X`. -/
theorem isOpen_setOf_fibreCohomology_of_isPullback (r : ℕ) :
    IsOpen {t : T |
      Module.finrank (T.residueField t) (fibreCohomology fT L t 1) = 0 ∧
      Module.finrank (T.residueField t) (fibreCohomology fT L t 0) = r} := by
  have : IsProper fT := isProper_of_isPullback fX a gT fT hT
  have : L.IsQuasicoherent := DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨R, _, _, ι, hι, y, q, hy, hsq⟩ := exists_affineChart fX a gT fT hT x
  have hO := isOpen_setOf_fibreCohomology_affine fX U hU hUaff (A := R)
    ((Scheme.Modules.pullback q).obj L) r
  set S := {t : T |
      Module.finrank (T.residueField t) (fibreCohomology fT L t 1) = 0 ∧
      Module.finrank (T.residueField t) (fibreCohomology fT L t 0) = r}
  have heq : ι.base ⁻¹' S = {z : Spec (.of R) |
      Module.finrank ((Spec (.of R)).residueField z)
          (fibreCohomology (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) fX)
            ((Scheme.Modules.pullback q).obj L) z 1) = 0 ∧
      Module.finrank ((Spec (.of R)).residueField z)
          (fibreCohomology (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k R))) fX)
            ((Scheme.Modules.pullback q).obj L) z 0) = r} := by
    ext z
    simp only [S, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [finrank_fibreCohomology_eq_of_isPullback fT L q _ ι hsq _ (Iso.refl _) z 1,
      finrank_fibreCohomology_eq_of_isPullback fT L q _ ι hsq _ (Iso.refl _) z 0]
  refine ⟨ι.base '' (ι.base ⁻¹' S), Set.image_preimage_subset _ _, ?_, ⟨y, ?_, hy⟩⟩
  · exact ι.isOpenEmbedding.isOpenMap _ (by rwa [heq])
  · rwa [Set.mem_preimage, hy]

include hU hUaff hT in
/-- The fibre Euler characteristic is locally constant, for an invertible module on any base change
of `X`. -/
theorem isLocallyConstant_fibreEuler_of_isPullback :
    IsLocallyConstant fun t : T ↦
      (Module.finrank (T.residueField t) (fibreCohomology fT L t 0) : ℤ) -
        Module.finrank (T.residueField t) (fibreCohomology fT L t 1) := by
  have : IsProper fT := isProper_of_isPullback fX a gT fT hT
  have : L.IsQuasicoherent := DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  obtain ⟨R, _, _, ι, hι, y, q, hy, hsq⟩ := exists_affineChart fX a gT fT hT x
  have hO := isLocallyConstant_fibreEuler_affine fX U hU hUaff (A := R)
    ((Scheme.Modules.pullback q).obj L)
  obtain ⟨V, hV, hyV, hVc⟩ := (IsLocallyConstant.iff_exists_open _).mp hO y
  refine ⟨ι.base '' V, ι.isOpenEmbedding.isOpenMap _ hV, ⟨y, hyV, hy⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have h := hVc z hz
  rwa [finrank_fibreCohomology_eq_of_isPullback fT L q _ ι hsq _ (Iso.refl _) z 1,
    finrank_fibreCohomology_eq_of_isPullback fT L q _ ι hsq _ (Iso.refl _) z 0,
    finrank_fibreCohomology_eq_of_isPullback fT L q _ ι hsq _ (Iso.refl _) y 1,
    finrank_fibreCohomology_eq_of_isPullback fT L q _ ι hsq _ (Iso.refl _) y 0, hy] at h

end General

end DCAG.TwoAffineCech
