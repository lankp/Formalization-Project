/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.InDegree
public import Preliminaries.MoreOnAlgebra.KFlat.ScalarBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The tensor product of complexes along a ring isomorphism

Restriction of scalars along a ring isomorphism commutes with the total tensor product of complexes
and preserves K-flat complexes.  For `ULift.{v} A ≃+* A` this computes the tensor product of
`DCAG.DerivedHom.derivedHomAdjunctionOverRing`, which is defined over `ULift.{v} A`.

## Main definitions

* `CochainComplex.DerivedTensor.restrictScalarsTensorComplexIso`: restriction of scalars commutes
  with the total tensor product.
* `CochainComplex.DerivedTensor.derivedTensorComparison`: the tensor product of
  `DCAG.DerivedHom.derivedHomAdjunctionOverRing` is the total tensor product, if the second complex
  is K-flat.

## Main results

* `CochainComplex.DerivedTensor.isKFlat_restrictScalars_of_ringEquiv`: restriction of scalars along
  a ring isomorphism preserves K-flat complexes.
-/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory
open CochainComplex.Tor (moduleTensorBifunctor)

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace CochainComplex.DerivedTensor

/-! ### Restriction of scalars along a ring isomorphism -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The identity map of a module, as a semilinear equivalence from its restriction of scalars
along a ring isomorphism. -/
def restrictScalarsLinearEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M : ModuleCat.{max u v} S) :
    LinearEquiv (σ' := (e.symm : S →+* R)) (e : R →+* S)
      ((ModuleCat.restrictScalars e.toRingHom).obj M) M where
  toFun := id
  invFun := id
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Restriction of scalars along a ring isomorphism commutes with the tensor product of modules. -/
def restrictScalarsTensorIso {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (M N : ModuleCat.{max u v} S) :
    ModuleCat.of R (TensorProduct R
      ((ModuleCat.restrictScalars e.toRingHom).obj M)
      ((ModuleCat.restrictScalars e.toRingHom).obj N)) ≅
    (ModuleCat.restrictScalars e.toRingHom).obj
      (ModuleCat.of S (TensorProduct S M N)) :=
  letI t := TensorProduct.congr (restrictScalarsLinearEquiv e M) (restrictScalarsLinearEquiv e N)
  letI : Module R (TensorProduct S M N) := Module.compHom (TensorProduct S M N) e.toRingHom
  LinearEquiv.toModuleIso { __ := t.toAddEquiv, map_smul' := t.map_smul' }

/-- `CochainComplex.DerivedTensor.restrictScalarsTensorIso` as an isomorphism of functors. -/
def restrictScalarsTensorNatIso
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) :
    (ModuleCat.restrictScalars.{max u v, u, v} e.toRingHom).prod
        (ModuleCat.restrictScalars.{max u v, u, v} e.toRingHom) ⋙
      CategoryTheory.Functor.uncurry.obj (moduleTensorBifunctor.{u, v} R) ≅
    CategoryTheory.Functor.uncurry.obj (moduleTensorBifunctor.{v, u} S) ⋙
      ModuleCat.restrictScalars.{max u v, u, v} e.toRingHom :=
  NatIso.ofComponents (fun X ↦ restrictScalarsTensorIso e X.1 X.2) fun f ↦
    ModuleCat.hom_ext (TensorProduct.ext (by ext x y; rfl))

/-- The double complex of the tensor products of the terms of two complexes.  Its total complex is
`CochainComplex.DerivedTensor.tensorComplex`; it is an abbreviation for the same reason. -/
@[ega "III 7.6.4"]
abbrev tensorBicomplex
    (R : Type u) [CommRing R]
    (K L : CochainComplex (ModuleCat.{max u v} R) ℤ) :=
  (((moduleTensorBifunctor.{u, v} R).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K).obj L

/-- Restriction of scalars along a ring isomorphism commutes with the double complex of tensor
products. -/
def restrictScalarsTensorBicomplexIso
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (K L : CochainComplex (ModuleCat.{max u v} S) ℤ) :
    tensorBicomplex R
      (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj K)
      (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj L) ≅
    HomologicalComplex₂.TotalMap.mapBicomplex (ModuleCat.restrictScalars e.toRingHom)
      (tensorBicomplex S K L) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun p ↦ HomologicalComplex.Hom.isoOfComponents
      (fun q ↦ restrictScalarsTensorIso e (K.X p) (L.X q))
      fun q q' _ ↦ ModuleCat.hom_ext (TensorProduct.ext (by ext x y; rfl)))
    fun p p' _ ↦ by
      ext q : 1
      exact ModuleCat.hom_ext (TensorProduct.ext (by ext x y; rfl))

/-- Restriction of scalars along a ring isomorphism commutes with the total tensor product. -/
def restrictScalarsTensorComplexIso
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (K L : CochainComplex (ModuleCat.{max u v} S) ℤ) :
    tensorComplex
      (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj K)
      (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj L) ≅
    ((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj
      (tensorComplex K L) :=
  HomologicalComplex₂.total.mapIso (restrictScalarsTensorBicomplexIso e K L) (.up ℤ) ≪≫
    HomologicalComplex₂.TotalMap.totalIso (c₁₂ := .up ℤ)
      (ModuleCat.restrictScalars.{max u v, u, v} e.toRingHom) (tensorBicomplex S K L)

/-- The map of double complexes that two maps of complexes induce. -/
private abbrev tensorBicomplexMap
    {R : Type u} [CommRing R]
    {K K' L L' : CochainComplex (ModuleCat.{max u v} R) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    tensorBicomplex R K L ⟶ tensorBicomplex R K' L' :=
  (((moduleTensorBifunctor.{u, v} R).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).map f).app L ≫
  (((moduleTensorBifunctor.{u, v} R).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)).obj K').map g

private lemma restrictScalarsTensorBicomplexIso_naturality
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S)
    {K K' L L' : CochainComplex (ModuleCat.{max u v} S) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    let E := ModuleCat.restrictScalars.{max u v, u, v} e.toRingHom
    let EC := E.mapHomologicalComplex (.up ℤ)
    tensorBicomplexMap (EC.map f) (EC.map g) ≫
        (restrictScalarsTensorBicomplexIso e K' L').hom =
      (restrictScalarsTensorBicomplexIso e K L).hom ≫
        ((EC.mapHomologicalComplex (.up ℤ)).map (tensorBicomplexMap f g)) := by
  ext p q : 2
  convert (restrictScalarsTensorNatIso e).hom.naturality (Prod.mkHom (f.f p) (g.f q)) using 1 <;>
    rfl

/-- `CochainComplex.DerivedTensor.restrictScalarsTensorComplexIso` is natural in both complexes. -/
theorem restrictScalarsTensorComplexIso_naturality
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S)
    {K K' L L' : CochainComplex (ModuleCat.{max u v} S) ℤ}
    (f : K ⟶ K') (g : L ⟶ L') :
    let E := ModuleCat.restrictScalars.{max u v, u, v} e.toRingHom
    let EC := E.mapHomologicalComplex (.up ℤ)
    HomologicalComplex.mapBifunctorMap (EC.map f) (EC.map g) (moduleTensorBifunctor R) (.up ℤ) ≫
      (restrictScalarsTensorComplexIso e K' L').hom =
    (restrictScalarsTensorComplexIso e K L).hom ≫
      EC.map (HomologicalComplex.mapBifunctorMap f g (moduleTensorBifunctor S) (.up ℤ)) := by
  let E := ModuleCat.restrictScalars.{max u v, u, v} e.toRingHom
  let EC := E.mapHomologicalComplex (.up ℤ)
  have h := congrArg (HomologicalComplex₂.total.map · (.up ℤ))
    (restrictScalarsTensorBicomplexIso_naturality e f g)
  have h₁ := (HomologicalComplex₂.total.map_comp _ _ _).symm.trans
    (h.trans (HomologicalComplex₂.total.map_comp _ _ _))
  exact ((CommSq.mk h₁).vert_comp ⟨(HomologicalComplex₂.TotalMap.totalIso_naturality
    (c₁₂ := .up ℤ) E (tensorBicomplex S K L) (tensorBicomplexMap f g)).symm⟩).w

/-- Restriction of scalars along a ring isomorphism preserves K-flat complexes. -/
theorem isKFlat_restrictScalars_of_ringEquiv
    {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    (e : R ≃+* S) (K : CochainComplex (ModuleCat.{max u v} S) ℤ)
    (hK : K.KFlat) :
    CochainComplex.KFlat
      (((ModuleCat.restrictScalars e.toRingHom).mapHomologicalComplex (.up ℤ)).obj K) := by
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, v, max u v} e
  let i := (ModuleCat.extendRestrictScalarsAdj.{v, v, u}
    e.symm.toRingHom).leftAdjointUniq E.toAdjunction
  let j := (NatIso.mapHomologicalComplex i (.up ℤ)).app K
  have h' := CochainComplex.KFlat.ScalarBaseChange.kFlat_extendScalars.{v, u, max u v}
    e.symm.toRingHom K hK
  intro M hM
  let B := (moduleTensorBifunctor.{u, v} R).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)
  let t := HomologicalComplex₂.total.mapIso ((B.obj M).mapIso j) (.up ℤ)
  exact HomologicalComplex.Acyclic.of_iso t (h' M hM)

/-! ### The ring in a larger universe -/

section

variable (A : Type u) [CommRing A]

/-- The equivalence of the derived categories of modules over `ULift.{v} A` and over `A` takes the
restriction of scalars of a complex to the complex. -/
def scalarEquivalenceQObjIso (K : CochainComplex (ModuleCat.{max u v} A) ℤ) :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    let E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
    E.functor.obj (DerivedCategory.Q.obj ((E₀.inverse.mapHomologicalComplex (.up ℤ)).obj K)) ≅
      DerivedCategory.Q.obj K :=
  letI E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
  (E₀.functor.mapDerivedCategoryFactors).app ((E₀.inverse.mapHomologicalComplex (.up ℤ)).obj K) ≪≫
    DerivedCategory.Q.mapIso ((NatIso.mapHomologicalComplex E₀.counitIso (.up ℤ)).app K)

variable {K K' L L' : CochainComplex (ModuleCat.{max u v} A) ℤ}

/-- `CochainComplex.DerivedTensor.scalarEquivalenceQObjIso` is natural. -/
theorem scalarEquivalenceQObjIso_naturality (f : K ⟶ L) :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    let E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
    E.functor.map (DerivedCategory.Q.map ((E₀.inverse.mapHomologicalComplex (.up ℤ)).map f)) ≫
        (scalarEquivalenceQObjIso A L).hom =
      (scalarEquivalenceQObjIso A K).hom ≫ DerivedCategory.Q.map f :=
  letI E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
  ((CommSq.mk (E₀.functor.mapDerivedCategoryFactors.hom.naturality _)).vert_comp
    (DerivedCategory.Q.map_commSq
      ⟨(NatIso.mapHomologicalComplex E₀.counitIso (.up ℤ)).hom.naturality f⟩)).w

/-- The inverse of `CochainComplex.DerivedTensor.scalarEquivalenceQObjIso` is natural. -/
theorem scalarEquivalenceQObjIso_inv_naturality (f : K ⟶ L) :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    let E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
    DerivedCategory.Q.map f ≫ (scalarEquivalenceQObjIso A L).inv =
      (scalarEquivalenceQObjIso A K).inv ≫
        E.functor.map (DerivedCategory.Q.map
          ((E₀.inverse.mapHomologicalComplex (.up ℤ)).map f)) := by
  intro E E₀
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (scalarEquivalenceQObjIso_naturality A f).symm

variable (K L) in
/-- The equivalence of the derived categories commutes with the total tensor product. -/
def scalarEquivalenceTensorComplexIso :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    let E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
    let K₀ := (E₀.inverse.mapHomologicalComplex (.up ℤ)).obj K
    let L₀ := (E₀.inverse.mapHomologicalComplex (.up ℤ)).obj L
    E.functor.obj (DerivedCategory.Q.obj (tensorComplex K₀ L₀)) ≅
      DerivedCategory.Q.obj (tensorComplex K L) :=
  (DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A).functor.mapIso
      (DerivedCategory.Q.mapIso (restrictScalarsTensorComplexIso
        (ULift.ringEquiv.{u, v} (R := A)).symm.symm K L)) ≪≫
    scalarEquivalenceQObjIso A (tensorComplex K L)

/-- `CochainComplex.DerivedTensor.scalarEquivalenceTensorComplexIso` is natural in both
complexes. -/
theorem scalarEquivalenceTensorComplexIso_naturality (f : K ⟶ K') (g : L ⟶ L') :
    let E := DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A
    let E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
    let s := HomologicalComplex.mapBifunctorMap
      ((E₀.inverse.mapHomologicalComplex (.up ℤ)).map f)
      ((E₀.inverse.mapHomologicalComplex (.up ℤ)).map g)
      (moduleTensorBifunctor (ULift.{v} A)) (.up ℤ)
    let t := HomologicalComplex.mapBifunctorMap f g (moduleTensorBifunctor A) (.up ℤ)
    E.functor.map (DerivedCategory.Q.map s) ≫
        (scalarEquivalenceTensorComplexIso A K' L').hom =
      (scalarEquivalenceTensorComplexIso A K L).hom ≫ DerivedCategory.Q.map t :=
  (((DCAG.DerivedHom.derivedScalarEquivalence.{u, v, max u v + 1} A).functor.map_commSq
    (DerivedCategory.Q.map_commSq ⟨restrictScalarsTensorComplexIso_naturality
      (ULift.ringEquiv.{u, v} (R := A)).symm.symm f g⟩)).vert_comp
        ⟨scalarEquivalenceQObjIso_naturality A _⟩).w

variable (K L) in
/-- The tensor product of `DCAG.DerivedHom.derivedHomAdjunctionOverRing` is the total tensor
product, if the second complex is K-flat. -/
def derivedTensorComparison (hL : L.KFlat) :
    let d := DCAG.DerivedHom.derivedHomAdjunctionOverRing A
    d.tensor.obj (DerivedCategory.Q.obj K, DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (tensorComplex K L) :=
  letI E₀ := DCAG.DerivedHom.uliftModuleEquivalence.{u, max u v, v} A
  (DCAG.DerivedHom.derivedHomAdjunctionOverRing A).tensor.mapIso
      ((scalarEquivalenceQObjIso.{u, v} A K).symm.prod
        (scalarEquivalenceQObjIso.{u, v} A L).symm) ≪≫
    DCAG.DerivedHom.derivedTensorModelIso (R := A)
      ((E₀.inverse.mapHomologicalComplex (.up ℤ)).obj K)
      ((E₀.inverse.mapHomologicalComplex (.up ℤ)).obj L)
      (isKFlat_restrictScalars_of_ringEquiv (ULift.ringEquiv.{u, v} (R := A)).symm.symm L hL) ≪≫
    scalarEquivalenceTensorComplexIso.{u, v} A K L

end

end CochainComplex.DerivedTensor

end
