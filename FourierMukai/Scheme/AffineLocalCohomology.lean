import FourierMukai.Scheme.AffineRecollement
import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence

/-!
# Explicit local cohomology for a principal affine open

This file is a candidate for `FourierMukai/Scheme/AffineLocalCohomology.lean`,
imported immediately after `AffineRecollement.lean`. It constructs the
degreewise mapping cone of the localization unit and its shift by `-1`.
-/

@[expose] public section

namespace RelativeFM

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe u

noncomputable section

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

namespace AffineLocalCohomology

/-- The extension/restriction adjunction, degreewise on cochain complexes. -/
noncomputable def openComplexAdjunction (A : Type u) [CommRing A] (f : A) :
    (ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ) ⊣
      (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ) := by
  letI : (ModuleCat.extendScalars.{u, u, u}
      (algebraMap A (Away A f))).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
      (algebraMap A (Away A f))).left_adjoint_additive
  exact Adjunction.mapComplex
    (ModuleCat.extendRestrictScalarsAdj (algebraMap A (Away A f)))
    (ComplexShape.up ℤ)

/-- The degreewise localization map `K ⟶ K ⊗[A] A[1/f]`, with the target
regarded again as a complex of `A`-modules. -/
noncomputable abbrev localizationMap (A : Type u) [CommRing A] (f : A)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    K ⟶ ((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙
      (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K :=
  (openComplexAdjunction A f).unit.app K

/-- Flat extension of scalars followed by exact restriction of scalars
preserves quasi-isomorphisms degreewise. -/
lemma quasiIso_openComplexMap (A : Type u) [CommRing A] (f : A)
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} (a : K ⟶ L) [QuasiIso a] :
    QuasiIso (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙
      (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map a) := by
  have hf : (algebraMap A (Away A f)).Flat :=
    RingHom.flat_algebraMap_iff.mpr (IsLocalization.flat _ (Submonoid.powers f))
  let : (ModuleCat.extendScalars.{u, u, u}
      (algebraMap A (Away A f))).Additive :=
    (ModuleCat.extendRestrictScalarsAdj.{u, u, u}
      (algebraMap A (Away A f))).left_adjoint_additive
  let : PreservesFiniteLimits
      (ModuleCat.extendScalars.{u, u, u} (algebraMap A (Away A f))) :=
    ModuleCat.preservesFiniteLimits_extendScalars_of_flat hf
  change QuasiIso
    (((ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map
    (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map a))
  infer_instance

/-- The functorial (unshifted) mapping cone of the localization unit. -/
noncomputable def coneFunctor (A : Type u) [CommRing A] (f : A) :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ where
  obj K := CochainComplex.mappingCone (localizationMap A f K)
  map {K L} a := CochainComplex.mappingCone.map
    (localizationMap A f K) (localizationMap A f L) a
    (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙
      (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map a)
    ((openComplexAdjunction A f).unit.naturality a)
  map_id K := by
    convert CochainComplex.mappingCone.map_id (localizationMap A f K) using 1
    ext n
    simp [CochainComplex.mappingCone.map]
  map_comp {K L M} a b := by
    convert CochainComplex.mappingCone.map_comp
        (localizationMap A f K) (localizationMap A f L) (localizationMap A f M)
        a (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
          (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map a)
        ((openComplexAdjunction A f).unit.naturality a)
        b (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
          (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
            (ComplexShape.up ℤ)).map b)
        ((openComplexAdjunction A f).unit.naturality b) using 1
    simp only [Functor.map_comp]

/-- The cone functor preserves quasi-isomorphisms: apply the triangulated
five lemma after localization to the derived category. -/
lemma quasiIso_coneFunctor_map (A : Type u) [CommRing A] (f : A)
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} (a : K ⟶ L) [QuasiIso a] :
    QuasiIso ((coneFunctor A f).map a) := by
  rw [← DerivedCategory.isIso_Q_map_iff_quasiIso]
  let Φ := DerivedCategory.Q.mapTriangle.map
    (CochainComplex.mappingCone.triangleMap
      (localizationMap A f K) (localizationMap A f L) a
      (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
        (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map a)
      ((openComplexAdjunction A f).unit.naturality a))
  change IsIso Φ.hom₃
  have : IsIso Φ.hom₁ := by
    change IsIso (DerivedCategory.Q.map a)
    infer_instance
  have : IsIso Φ.hom₂ := by
    change IsIso (DerivedCategory.Q.map
      (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙
        (ModuleCat.restrictScalars (algebraMap A (Away A f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map a))
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    exact quasiIso_openComplexMap A f a
  exact isIso₃_of_isIso₁₂ Φ
    (DerivedCategory.mappingCone_triangle_distinguished (localizationMap A f K))
    (DerivedCategory.mappingCone_triangle_distinguished (localizationMap A f L))
    inferInstance inferInstance

/-- The degreewise local-cohomology complex `cone(K ⟶ K[1/f])[-1]`. -/
noncomputable def complexFunctor (A : Type u) [CommRing A] (f : A) :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  coneFunctor A f ⋙ shiftFunctor _ (-1 : ℤ)

/-- Shifting the cone by `-1` preserves quasi-isomorphisms. -/
lemma quasiIso_complexFunctor_map (A : Type u) [CommRing A] (f : A)
    {K L : CochainComplex (ModuleCat.{u} A) ℤ} (a : K ⟶ L) [QuasiIso a] :
    QuasiIso ((complexFunctor A f).map a) := by
  let : QuasiIso ((coneFunctor A f).map a) := quasiIso_coneFunctor_map A f a
  change QuasiIso (((coneFunctor A f).map a)⟦(-1 : ℤ)⟧')
  infer_instance

/-- The shifted cone functor followed by `Q` inverts quasi-isomorphisms. -/
lemma complexFunctor_invertsQuasiIso (A : Type u) [CommRing A] (f : A) :
    (HomologicalComplex.quasiIso (ModuleCat.{u} A)
      (ComplexShape.up ℤ)).IsInvertedBy (complexFunctor A f ⋙ DerivedCategory.Q) := by
  intro K L a ha
  let : QuasiIso a := ha
  change IsIso (DerivedCategory.Q.map ((complexFunctor A f).map a))
  exact Localization.inverts DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)) _
    (quasiIso_complexFunctor_map A f a)

/-- Local cohomology on the unbounded derived category, obtained without
resolutions from the degreewise localization fibre. -/
noncomputable def derivedFunctor (A : Type u) [CommRing A] (f : A) :
    AffineD A ⥤ AffineD A :=
  Localization.lift (complexFunctor A f ⋙ DerivedCategory.Q)
    (complexFunctor_invertsQuasiIso A f) DerivedCategory.Q

/-- The derived local-cohomology functor is computed by the explicit shifted
cone on cochain-complex representatives. -/
noncomputable def derivedFunctorFactors (A : Type u) [CommRing A] (f : A) :
    DerivedCategory.Q ⋙ derivedFunctor A f ≅ complexFunctor A f ⋙ DerivedCategory.Q :=
  Localization.fac (complexFunctor A f ⋙ DerivedCategory.Q)
    (complexFunctor_invertsQuasiIso A f) DerivedCategory.Q

/-- Extension of scalars turns every localization unit into an isomorphism. -/
lemma isIso_extendScalars_localizationMap (A : Type u) [CommRing A] (f : A)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIso (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
      (ComplexShape.up ℤ)).map (localizationMap A f K)) := by
  let : ∀ n, IsIso ((((ModuleCat.extendScalars
      (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ)).map (localizationMap A f K)).f n) := by
    intro n
    change IsIso ((ModuleCat.extendScalars (algebraMap A (Away A f))).map
      ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
        (algebraMap A (Away A f))).unit.app (K.X n)))
    exact IsIso.of_isIso_fac_right
      ((ModuleCat.extendRestrictScalarsAdj.{u, u, u}
        (algebraMap A (Away A f))).left_triangle_components (K.X n))
  exact HomologicalComplex.Hom.isIso_of_components _

/-- Derived extension of scalars also turns the localization map into an
isomorphism. -/
lemma isIso_derivedExtensionScalars_localizationMap
    (A : Type u) [CommRing A] (f : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsIso ((derivedExtensionScalars A f).map
      (DerivedCategory.Q.map (localizationMap A f K))) := by
  let := isIso_extendScalars_localizationMap A f K
  have : IsIso ((derivedExtensionScalarsFactors A f).hom.app K ≫
      ((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q).map (localizationMap A f K)) := by
    change IsIso ((derivedExtensionScalarsFactors A f).hom.app K ≫
      DerivedCategory.Q.map
        (((ModuleCat.extendScalars (algebraMap A (Away A f))).mapHomologicalComplex
          (ComplexShape.up ℤ)).map (localizationMap A f K)))
    infer_instance
  exact IsIso.of_isIso_fac_right
    ((derivedExtensionScalarsFactors A f).hom.naturality (localizationMap A f K))

/-- Applying derived extension of scalars to explicit local cohomology gives
zero on complex representatives. -/
lemma isZero_derivedExtensionScalars_derivedFunctor_Q
    (A : Type u) [CommRing A] (f : A) (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    IsZero ((derivedExtensionScalars A f).obj
      ((derivedFunctor A f).obj (DerivedCategory.Q.obj K))) := by
  let φ := localizationMap A f K
  let T := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCocone.triangle φ)
  have hT : T ∈ distTriang (AffineD A) :=
    DerivedCategory.mappingCocone_triangle_distinguished φ
  let LT := (derivedExtensionScalars A f).mapTriangle.obj T
  have hLT : LT ∈ distTriang (AffineD (Away A f)) :=
    (derivedExtensionScalars A f).map_distinguished T hT
  have hzero : IsZero LT.obj₁ := by
    have : IsIso LT.mor₂ := by
      change IsIso ((derivedExtensionScalars A f).map (DerivedCategory.Q.map φ))
      exact isIso_derivedExtensionScalars_localizationMap A f K
    exact LT.isZero₁_of_isIso₂ hLT inferInstance
  exact hzero.of_iso ((derivedExtensionScalars A f).mapIso
    ((derivedFunctorFactors A f).app K))

/-- Derived extension of scalars kills explicit local cohomology on every
object. -/
lemma isZero_derivedExtensionScalars_derivedFunctor
    (A : Type u) [CommRing A] (f : A) (X : AffineD A) :
    IsZero ((derivedExtensionScalars A f).obj ((derivedFunctor A f).obj X)) := by
  let K := DerivedCategory.Q.objPreimage X
  let e := DerivedCategory.Q.objObjPreimageIso X
  exact (isZero_derivedExtensionScalars_derivedFunctor_Q A f K).of_iso
    ((derivedExtensionScalars A f).mapIso ((derivedFunctor A f).mapIso e)).symm

/-- The canonical componentwise map from the shifted cone to `K`.
Naturality is deliberately left for a later triangle-level proof. -/
noncomputable abbrev complexCounitApp (A : Type u) [CommRing A] (f : A)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    (complexFunctor A f).obj K ⟶ K :=
  CochainComplex.mappingCocone.fst (localizationMap A f K)

#print axioms quasiIso_openComplexMap
#print axioms quasiIso_coneFunctor_map
#print axioms quasiIso_complexFunctor_map
#print axioms coneFunctor
#print axioms complexFunctor
#print axioms derivedFunctor
#print axioms derivedFunctorFactors

end AffineLocalCohomology

end
end RelativeFM
