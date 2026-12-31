/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/AffineModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.LimitsOfSchemes.TwoAffineCech.OverScheme
public import SchemeTheory.ConstructionsOfSchemes.TwoAffineCech.ModuleIso

/-!
# The Čech complex of an invertible module on a base change to an affine scheme

Let `X` be a proper scheme over a field `k`, covered by two affine opens, `A` a `k`-algebra and `L`
an invertible module on `X_A`. The Čech complex of `L` has two terms, flat over `A`, and is
quasi-isomorphic after every base change to a complex of two finite projective `A`-modules. The
proof descends `L` to `X_{A'}` for a finitely generated subalgebra `A'`, which is Noetherian.

## Main results

* `DCAG.TwoAffineCech.hasFiniteProjectiveModel_affine`: the complex of finite projective modules.
* `DCAG.TwoAffineCech.flat_cech`: the flatness of the terms.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.FibreCohomology
open scoped TensorProduct

universe u

namespace DCAG.TwoAffineCech

variable {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) [IsProper fX]
  (U : Cover.{u} → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))
  {A : Type u} [CommRing A] [Algebra k A]

/-- A property of morphisms that is stable under base change passes from `X ⟶ Spec k` to
`X_A ⟶ Spec A`. -/
private theorem fst_of_baseChange {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (.of k))
    {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange] (hf : P fX)
    {A : Type u} [CommRing A] [Algebra k A] :
    P (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX) :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).flip hf

/-- The projection `X_A ⟶ X` is affine. -/
private theorem isAffineHom_snd_baseChange {k : Type u} [Field k] {X : Scheme.{u}}
    (fX : X ⟶ Spec (.of k)) {A : Type u} [CommRing A] [Algebra k A] :
    IsAffineHom (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX) :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX)
    (isAffineHom_of_isAffine _)

/-- An invertible module is of finite presentation. -/
private theorem isFinitePresentation_of_isInvertible {Y : Scheme.{u}} (L : Y.Modules)
    (hL : SheafOfModules.IsInvertible _ _ L) : L.IsFinitePresentation :=
  haveI : DCAG.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := hL
  DCAG.Divisors.isFinitePresentation_of_isInvertible _ L

/-- An invertible module on a scheme that is flat over `Z` is flat over `Z`. -/
private theorem isFlatOver_of_isInvertible {Y Z : Scheme.{u}} (f : Y ⟶ Z) [Flat f] (L : Y.Modules)
    [L.IsQuasicoherent] (hL : DCAG.SheafOfModules.IsInvertible _ _ L) :
    IsFlatOver f.toLRSHom.toShHom L :=
  haveI : DCAG.SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property L := hL
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L :=
    (DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry L).mp
      (DCAG.Divisors.isFiniteLocallyFree_of_isInvertible _ L)
  AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f L

include hU hUaff in
/-- If `A` is a finitely generated `k`-algebra, then an invertible module on `X_A` is quasi-coherent
and its Čech differential has a model by finite projective `A`-modules. -/
private theorem hasFiniteProjectiveModel_of_finiteType [Algebra.FiniteType k A]
    (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
    (hL : SheafOfModules.IsInvertible _ _ L) :
    L.IsQuasicoherent ∧ DCAG.TwoTermComplex.HasFiniteProjectiveModel
      (cechD (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX)
        (fun i ↦ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⁻¹ᵁ U i) L) := by
  set fA := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX
  set pA := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX
  have : IsProper fA := fst_of_baseChange fX (P := @IsProper) inferInstance
  have : Flat fA := fst_of_baseChange fX (P := @Flat) inferInstance
  have : IsAffineHom pA := isAffineHom_snd_baseChange fX
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have : IsLocallyNoetherian (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX) :=
    LocallyOfFiniteType.isLocallyNoetherian fA
  have : L.IsFinitePresentation := isFinitePresentation_of_isInvertible L hL
  have : L.IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation L inferInstance
  have : L.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent L).1
  exact ⟨this, hasFiniteProjectiveModel fA (fun i ↦ pA ⁻¹ᵁ U i) L (top_eq_iSup_preimage pA U hU)
    (fun i ↦ (hUaff i).preimage pA) (isFlatOver_of_isInvertible fA L hL)⟩

omit [IsProper fX] in
/-- For a subalgebra `A'` of `A`, the projection `X_A ⟶ X_{A'}` is a base change of
`Spec A ⟶ Spec A'`. -/
private theorem isPullback_of_comp_snd {A' : Subalgebra k A}
    (p : pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX)
    (h₁ : p ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom))
    (h₂ : p ≫ pullback.snd _ _ = pullback.snd _ _) :
    IsPullback p (pullback.fst _ _) (pullback.fst _ _)
      (Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom)) := by
  have hcomp : Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A')) =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) :=
    (Spec.map_comp _ _).symm
  refine IsPullback.of_right ?_ h₁ (IsPullback.of_hasPullback _ _).flip
  rw [h₂, hcomp]
  exact (IsPullback.of_hasPullback _ _).flip

include hU hUaff in
/-- The Čech differential of an invertible module on `X_A` has a model by finite projective
`A`-modules. -/
theorem hasFiniteProjectiveModel_affine
    (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
    [DCAG.Ample.IsInvertibleModule _ L] :
    DCAG.TwoTermComplex.HasFiniteProjectiveModel
      (cechD (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX)
        (fun i ↦ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⁻¹ᵁ U i) L) := by
  have : CompactSpace X := ⟨QuasiCompact.isCompact_preimage (f := fX) _ isOpen_univ isCompact_univ⟩
  have := quasiSeparatedSpace_of_quasiSeparated fX
  obtain ⟨A', hA', L', hL', p, hp₁, hp₂, ⟨e⟩⟩ :=
    DCAG.FGSubalgebraLimit.exists_fg_subalgebra_isInvertible_pullback_iso X fX L
      (isInvertible_of_isInvertibleModule L)
  set fA := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX
  set pA := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX
  set fA' := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX
  set pA' := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX
  have hsq : IsPullback p fA fA' (Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom)) :=
    isPullback_of_comp_snd fX p hp₁ hp₂
  have : IsSeparated fA' := fst_of_baseChange fX (P := @IsSeparated) inferInstance
  have : IsSeparated fA := fst_of_baseChange fX (P := @IsSeparated) inferInstance
  have : IsAffineHom pA' := isAffineHom_snd_baseChange fX
  have : Algebra.FiniteType k A' := (Subalgebra.fg_iff_finiteType _).1 hA'
  obtain ⟨_, hmodel⟩ := hasFiniteProjectiveModel_of_finiteType fX U hU hUaff L' hL'
  have : Flat fA' := fst_of_baseChange fX (P := @Flat) inferInstance
  have hUaff' : ∀ i, IsAffineOpen (pA' ⁻¹ᵁ U i) := fun i ↦ (hUaff i).preimage pA'
  have := flat_X fA' (fun i ↦ pA' ⁻¹ᵁ U i) L' hUaff'
    (isFlatOver_of_isInvertible fA' L' hL') 1
  let φ : A' →+* A := (Subalgebra.val A').toRingHom
  let : Algebra A' A := φ.toAlgebra
  have h1 := (hmodel.baseChange A).of_linearEquiv _ _ _
    (baseChangeEquiv_comm φ fA' fA p hsq (fun i ↦ pA' ⁻¹ᵁ U i) L' hUaff')
  have hcover : (fun i ↦ p ⁻¹ᵁ (pA' ⁻¹ᵁ U i)) = fun i ↦ pA ⁻¹ᵁ U i :=
    funext fun i ↦ by rw [← Scheme.Hom.comp_preimage, hp₂]
  have h2 : DCAG.TwoTermComplex.HasFiniteProjectiveModel
      (cechD fA (fun i ↦ pA ⁻¹ᵁ U i) ((Scheme.Modules.pullback p).obj L')) :=
    hcover ▸ h1
  exact h2.of_linearEquiv _ _ _ (cechD_congr fA (fun i ↦ pA ⁻¹ᵁ U i) e.symm)

variable
  (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
  [DCAG.Ample.IsInvertibleModule _ L]

/-- The projection `X_A ⟶ Spec A`. -/
abbrev baseFamily : pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⟶ Spec (.of A) :=
  pullback.fst _ _

/-- The covering of `X_A` by the inverse images of the two affine opens of `X`. -/
abbrev baseCover :
    Cover.{u} → (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Opens :=
  fun i ↦ pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⁻¹ᵁ U i

omit [IsProper fX] [DCAG.Ample.IsInvertibleModule _ L] in
include hUaff in
/-- The members of the covering of `X_A` are affine. -/
theorem isAffineOpen_baseCover (i : Cover.{u}) : IsAffineOpen (baseCover fX U (A := A) i) :=
  have : IsAffineHom (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX) :=
    isAffineHom_snd_baseChange fX
  (hUaff i).preimage _

/-- The projection `X_A ⟶ Spec A` is separated. -/
instance : IsSeparated (baseFamily fX (A := A)) :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).flip
    inferInstance

/-- The projection `X_A ⟶ Spec A` is proper. -/
instance : IsProper (baseFamily fX (A := A)) :=
  MorphismProperty.of_isPullback
    (IsPullback.of_hasPullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).flip
    inferInstance

omit [IsProper fX] in
/-- An invertible module on `X_A` is flat over `A`. -/
theorem isFlatOver_of_isInvertibleModule :
    IsFlatOver (baseFamily fX (A := A)).toLRSHom.toShHom L := by
  have : Flat (baseFamily fX (A := A)) := fst_of_baseChange fX (P := @Flat) inferInstance
  exact isFlatOver_of_isInvertible _ L (isInvertible_of_isInvertibleModule L)

include hUaff in
/-- The terms of the Čech complex of an invertible module on `X_A` are flat over `A`. -/
theorem flat_cech (n : ℕ) :
    Module.Flat A
      ((DCAG.Cech.alternatingCechModuleComplex (baseFamily fX) (baseCover fX U) L).X n) :=
  have : L.IsQuasicoherent := DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  flat_X (baseFamily fX) (baseCover fX U) L (isAffineOpen_baseCover fX U hUaff)
    (isFlatOver_of_isInvertibleModule fX L) n

end DCAG.TwoAffineCech
