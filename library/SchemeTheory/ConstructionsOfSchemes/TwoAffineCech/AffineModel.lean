/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwoAffineCech/AffineModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.TwoAffineCech.OverScheme
public import SchemeTheory.ConstructionsOfSchemes.TwoAffineCech.ModuleIso

/-!
# A finite projective model of the two-term Čech complex over an arbitrary affine base

Let `X` be proper over a field `k`, covered by two affine opens, and let `L` be an invertible
module on `X_A` for an arbitrary `k`-algebra `A`. Then the two-term Čech differential of `L` has
a finite projective model over `A`: `L` descends to `X_{A'}` for a finitely generated, hence
Noetherian, subalgebra `A'`
(`DCAG.FGSubalgebraLimit.exists_fg_subalgebra_isInvertible_pullback_iso`), over which the model
exists, and the model base changes.

Consequently, when every fibre has vanishing `H¹`, the differential is onto and its kernel
`H⁰(X_A, L)` is a finite projective `A`-module, commuting with arbitrary base change, whose rank
at a point is the dimension of `H⁰` of the fibre.

## Main results

* `DCAG.TwoAffineCech.hasFiniteProjectiveModel_affine`: the two-term Čech differential of an
  invertible module on `X_A` has a finite projective model over `A`.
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

/-- A morphism property stable under base change passes from `X` to the projection `X_A ⟶ Spec A`.
-/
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

/-- An invertible module on a scheme flat over `Z` is flat over `Z`. -/
private theorem isFlatOver_of_isInvertible {Y Z : Scheme.{u}} (f : Y ⟶ Z) [Flat f] (L : Y.Modules)
    [L.IsQuasicoherent] (hL : SheafOfModules.IsInvertible _ _ L) :
    IsFlatOver f.toLRSHom.toShHom L :=
  haveI : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} L :=
    (DCAG.FiniteLocallyFree.isFiniteLocallyFree_iff_algebraicGeometry L).mp
      (@DCAG.Divisors.isFiniteLocallyFree_of_isInvertible _ L hL)
  AlgebraicGeometry.VectorBundleCodimensionOne.isFlatOver_of_isFiniteLocallyFree f L

include hU hUaff in
/-- **The two-term Čech differential of an invertible module on `X_A` has a finite projective
model**, for an arbitrary `k`-algebra `A`. -/
theorem hasFiniteProjectiveModel_affine
    (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
    [DCAG.Ample.IsInvertibleModule _ L] :
    DCAG.TwoTermComplex.HasFiniteProjectiveModel
      (cechD (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX)
        (fun i => pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⁻¹ᵁ U i) L) := by
  have : CompactSpace X := ⟨QuasiCompact.isCompact_preimage (f := fX) _ isOpen_univ isCompact_univ⟩
  have : QuasiSeparatedSpace X := quasiSeparatedSpace_of_quasiSeparated fX
  obtain ⟨A', hA', L', hL', p, hp₁, hp₂, ⟨e⟩⟩ :=
    DCAG.FGSubalgebraLimit.exists_fg_subalgebra_isInvertible_pullback_iso X fX L
      (isInvertible_of_isInvertibleModule L)
  set fA := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX
  set pA := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX
  set fA' := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX
  set pA' := pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX
  have hsqA' : IsPullback fA' pA' (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX :=
    IsPullback.of_hasPullback _ _
  have hcomp : Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap k A')) =
        Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
    rw [← Spec.map_comp]; rfl
  have hbig : IsPullback (p ≫ pA') fA fX
      (Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k A'))) := by
    rw [hp₂, hcomp]; exact (IsPullback.of_hasPullback _ _).flip
  have hsq : IsPullback p fA fA' (Spec.map (CommRingCat.ofHom (Subalgebra.val A').toRingHom)) :=
    IsPullback.of_right hbig hp₁ hsqA'.flip
  have : IsProper fA' := fst_of_baseChange fX (P := @IsProper) inferInstance
  have : IsSeparated fA' := fst_of_baseChange fX (P := @IsSeparated) inferInstance
  have : IsSeparated fA := fst_of_baseChange fX (P := @IsSeparated) inferInstance
  have : IsAffineHom pA' := isAffineHom_snd_baseChange fX
  have : IsAffineHom pA := isAffineHom_snd_baseChange fX
  have : Algebra.FiniteType k A' := (Subalgebra.fg_iff_finiteType _).1 hA'
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing k A'
  have : IsLocallyNoetherian (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A'))) fX) :=
    LocallyOfFiniteType.isLocallyNoetherian fA'
  have : L'.IsFinitePresentation := @DCAG.Divisors.isFinitePresentation_of_isInvertible _ L' hL'
  have : L'.IsCoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isFinitePresentation L' inferInstance
  have : L'.IsQuasicoherent :=
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent L').1
  have : Flat fA' := fst_of_baseChange fX (P := @Flat) inferInstance
  have hflat : IsFlatOver fA'.toLRSHom.toShHom L' := isFlatOver_of_isInvertible fA' L' hL'
  have hU' := top_eq_iSup_preimage pA' U hU
  have hUaff' : ∀ i, IsAffineOpen (pA' ⁻¹ᵁ U i) := fun i => (hUaff i).preimage pA'
  have hmodel := hasFiniteProjectiveModel fA' (fun i => pA' ⁻¹ᵁ U i) L' hU' hUaff' hflat
  have := flat_X fA' (fun i => pA' ⁻¹ᵁ U i) L' hUaff' hflat 1
  let φ : A' →+* A := (Subalgebra.val A').toRingHom
  let : Algebra A' A := φ.toAlgebra
  have h1 := (hmodel.baseChange A).of_linearEquiv _ _ _
    (baseChangeEquiv_comm φ fA' fA p hsq (fun i => pA' ⁻¹ᵁ U i) L' hUaff')
  have hcover : (fun i => p ⁻¹ᵁ (pA' ⁻¹ᵁ U i)) = fun i => pA ⁻¹ᵁ U i := by
    funext i
    rw [← Scheme.Hom.comp_preimage, hp₂]
  have h2 : DCAG.TwoTermComplex.HasFiniteProjectiveModel
      (cechD fA (fun i => pA ⁻¹ᵁ U i) ((Scheme.Modules.pullback p).obj L')) :=
    hcover ▸ h1
  exact h2.of_linearEquiv _ _ _ (cechD_congr fA (fun i => pA ⁻¹ᵁ U i) e.symm)

end DCAG.TwoAffineCech

namespace DCAG.TwoAffineCech

variable {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (.of k)) [IsProper fX]
  (U : Cover.{u} → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i) (hUaff : ∀ i, IsAffineOpen (U i))
  {A : Type u} [CommRing A] [Algebra k A]
  (L : (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Modules)
  [DCAG.Ample.IsInvertibleModule _ L]

/-- The projection `X_A ⟶ Spec A` of the base change of `X` to `Spec A`. -/
abbrev baseFamily : pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⟶ Spec (.of A) :=
  pullback.fst _ _

/-- The two-affine cover of `X_A` induced by the cover of `X`. -/
abbrev baseCover :
    Cover.{u} → (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX).Opens :=
  fun i => pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap k A))) fX ⁻¹ᵁ U i

omit [IsProper fX] [DCAG.Ample.IsInvertibleModule _ L] in
include hUaff in
/-- Each open `baseCover fX U i` of `X_A` is affine. -/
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
/-- The terms of the two-term Čech complex of an invertible module on `X_A` are flat. -/
theorem flat_cech (n : ℕ) :
    Module.Flat A
      ((DCAG.Cech.alternatingCechModuleComplex (baseFamily fX) (baseCover fX U) L).X n) :=
  have : L.IsQuasicoherent := DCAG.AmpleGlobalGeneration.isQuasicoherent_of_isInvertibleModule L
  flat_X (baseFamily fX) (baseCover fX U) L (isAffineOpen_baseCover fX U hUaff)
    (isFlatOver_of_isInvertibleModule fX L) n

end DCAG.TwoAffineCech
