/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedComposition.lean,
DerivedSectionsOnDerivedObjects.lean, GlobalDerivedHomTransport.lean and
GlobalDerivedHomShiftNaturality.lean of the same folder
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom

/-!
# The derived internal Hom at objects of the derived category

Let `(C, O)` be a ringed site. Every object of `D(O)` is represented by a K-injective complex, and
every morphism between the classes of two K-injective complexes comes from a morphism of complexes.
This file compares `RSheafHom(L, M)` with `RSheafHom(A, I)` for complexes `A` and `I` that represent
`L` and `M`.

## Main definitions

* `AlgebraicGeometry.RingedSite.kInjectiveModel`: a K-injective complex that represents an object of
  `D(O)`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomObjectsModelIso`: the isomorphism
  `RSheafHom(L, M) ≅ RSheafHom(A, I)`.
* `AlgebraicGeometry.RingedSite.derivedSheafHomModelIso`: the isomorphism
  `RSheafHom(L, M) ≅ SheafHom(A, I)` for a K-injective complex `I`.

## Main results

* `AlgebraicGeometry.RingedSite.exists_Q_map_eq_of_isKInjective`: a morphism of `D(O)` from a
  complex to a K-injective complex comes from a morphism of complexes.
* `AlgebraicGeometry.RingedSite.derivedSheafHomObjectsModelIso_hom_naturality`: the comparison is
  natural.
* `AlgebraicGeometry.RingedSite.derivedSheafHomModelIso_hom_naturality`: so is the comparison with
  `SheafHom(A, I)`.

## References

* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
-/

@[expose] public noncomputable section

open CategoryTheory DCAG.SheafOfModules.Tensor DerivedCategory Opposite

universe u d

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u}) [HasDerivedCategory.{d} (SheafOfModules.{u} (ringSheaf X.O))]

/-- A K-injective complex that represents the object `Z` of the derived category. -/
def kInjectiveModel (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ :=
  (kInjectiveResolution X).obj (Q.objPreimage Z)

/-- `kInjectiveModel X Z` is K-injective. -/
instance isKInjective_kInjectiveModel
    (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    (kInjectiveModel X Z).IsKInjective :=
  inferInstanceAs ((kInjectiveResolution X).obj (Q.objPreimage Z)).IsKInjective

/-- `kInjectiveModel X Z` represents `Z`. -/
def kInjectiveModelIso (Z : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))) :
    Q.obj (kInjectiveModel X Z) ≅ Z :=
  (asIso (Q.map ((kInjectiveAugmentation X).app (Q.objPreimage Z)))).symm ≪≫ Q.objObjPreimageIso Z

/-- A morphism of the derived category from a complex to a K-injective complex is the class of a
morphism of complexes. -/
theorem exists_Q_map_eq_of_isKInjective
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ} [I.IsKInjective]
    (φ : Q.obj A ⟶ Q.obj I) : ∃ h : A ⟶ I, Q.map h = φ := by
  obtain ⟨g, hg⟩ := (CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj A) I).surjective
      ((quotientCompQhIso _).hom.app A ≫ φ ≫ (quotientCompQhIso _).inv.app I)
  obtain ⟨h, rfl⟩ := (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map_surjective g
  have hnat := quotientCompQhIso_hom_naturality h
  rw [hg] at hnat
  exact ⟨h, by simpa using hnat.symm⟩

/-- `RSheafHom` is functorial in both variables at once. -/
theorem derivedSheafHomBifunctor_map_comp
    {L L' L'' M M' M'' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    (φ : L' ⟶ L) (ψ : M ⟶ M') (φ' : L'' ⟶ L') (ψ' : M' ⟶ M'') :
    (((derivedSheafHomBifunctor X).map φ.op).app M ≫
          ((derivedSheafHomBifunctor X).obj (op L')).map ψ) ≫
        (((derivedSheafHomBifunctor X).map φ'.op).app M' ≫
          ((derivedSheafHomBifunctor X).obj (op L'')).map ψ') =
      ((derivedSheafHomBifunctor X).map (φ' ≫ φ).op).app M ≫
        ((derivedSheafHomBifunctor X).obj (op L'')).map (ψ ≫ ψ') := by
  simp [NatTrans.naturality_assoc]

/-- The isomorphism `RSheafHom(L, M) ≅ RSheafHom(A, I)` for complexes `A` and `I` that represent `L`
and `M`. -/
def derivedSheafHomObjectsModelIso
    {L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (eA : Q.obj A ≅ L) (eI : Q.obj I ≅ M) :
    ((derivedSheafHomBifunctor X).obj (op L)).obj M ≅
      ((derivedSheafHomBifunctor X).obj (op (Q.obj A))).obj (Q.obj I) :=
  ((derivedSheafHomBifunctor X).mapIso eA.op).app M ≪≫
    ((derivedSheafHomBifunctor X).obj (op (Q.obj A))).mapIso eI.symm

/-- `derivedSheafHomObjectsModelIso` is induced by `A ≅ L` and `M ≅ I`. -/
theorem derivedSheafHomObjectsModelIso_hom
    {L M : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
    {A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
    (eA : Q.obj A ≅ L) (eI : Q.obj I ≅ M) :
    (derivedSheafHomObjectsModelIso X eA eI).hom =
      ((derivedSheafHomBifunctor X).map eA.hom.op).app M ≫
        ((derivedSheafHomBifunctor X).obj (op (Q.obj A))).map eI.inv := rfl

/-- `derivedSheafHomObjectsModelIso` is the identity for the complexes themselves. -/
theorem derivedSheafHomObjectsModelIso_refl
    (A I : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ) :
    (derivedSheafHomObjectsModelIso X (Iso.refl (Q.obj A)) (Iso.refl (Q.obj I))).hom = 𝟙 _ := by
  simp [derivedSheafHomObjectsModelIso]

variable {L L' M M' : DerivedCategory (SheafOfModules.{u} (ringSheaf X.O))}
  {A A' I I' : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}

/-- `derivedSheafHomObjectsModelIso` is natural: if `a` and `b` represent `φ` and `ψ`, then it
carries the morphism induced by `φ` and `ψ` to the morphism induced by `a` and `b`. -/
theorem derivedSheafHomObjectsModelIso_hom_naturality
    (eA : Q.obj A ≅ L) (eA' : Q.obj A' ≅ L') (eI : Q.obj I ≅ M) (eI' : Q.obj I' ≅ M')
    (φ : L' ⟶ L) (ψ : M ⟶ M') (a : A' ⟶ A) (b : I ⟶ I')
    (ha : Q.map a = eA'.hom ≫ φ ≫ eA.inv) (hb : Q.map b = eI.hom ≫ ψ ≫ eI'.inv) :
    (((derivedSheafHomBifunctor X).map φ.op).app M ≫
          ((derivedSheafHomBifunctor X).obj (op L')).map ψ) ≫
        (derivedSheafHomObjectsModelIso X eA' eI').hom =
      (derivedSheafHomObjectsModelIso X eA eI).hom ≫
        (((derivedSheafHomBifunctor X).map (Q.map a).op).app (Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj A'))).map (Q.map b)) := by
  have hA : Q.map a ≫ eA.hom = eA'.hom ≫ φ := by simp [ha]
  have hB : eI.inv ≫ Q.map b = ψ ≫ eI'.inv := by simp [hb]
  rw [derivedSheafHomObjectsModelIso_hom, derivedSheafHomObjectsModelIso_hom,
    derivedSheafHomBifunctor_map_comp, derivedSheafHomBifunctor_map_comp, hA, hB]

/-- The inverse of `derivedSheafHomObjectsModelIso` is natural. -/
theorem derivedSheafHomObjectsModelIso_inv_naturality
    (eA : Q.obj A ≅ L) (eA' : Q.obj A' ≅ L') (eI : Q.obj I ≅ M) (eI' : Q.obj I' ≅ M')
    (φ : L' ⟶ L) (ψ : M ⟶ M') (a : A' ⟶ A) (b : I ⟶ I')
    (ha : Q.map a = eA'.hom ≫ φ ≫ eA.inv) (hb : Q.map b = eI.hom ≫ ψ ≫ eI'.inv) :
    (((derivedSheafHomBifunctor X).map (Q.map a).op).app (Q.obj I) ≫
          ((derivedSheafHomBifunctor X).obj (op (Q.obj A'))).map (Q.map b)) ≫
        (derivedSheafHomObjectsModelIso X eA' eI').inv =
      (derivedSheafHomObjectsModelIso X eA eI).inv ≫
        (((derivedSheafHomBifunctor X).map φ.op).app M ≫
          ((derivedSheafHomBifunctor X).obj (op L')).map ψ) := by
  rw [Iso.comp_inv_eq, Category.assoc,
    derivedSheafHomObjectsModelIso_hom_naturality X eA eA' eI eI' φ ψ a b ha hb,
    Iso.inv_hom_id_assoc]

/-- For a complex `A` that represents `L` and a K-injective complex `I` that represents `M`, the
object `RSheafHom(L, M)` is the class of the complex `SheafHom(A, I)`. -/
@[stacks 0A97]
def derivedSheafHomModelIso [I.IsKInjective] (eA : Q.obj A ≅ L) (eI : Q.obj I ≅ M) :
    ((derivedSheafHomBifunctor X).obj (op L)).obj M ≅ Q.obj (sheafHomComplex X A I).obj :=
  derivedSheafHomObjectsModelIso X eA eI ≪≫ derivedSheafHomComparison X A I

/-- `derivedSheafHomModelIso` is natural: if `a` and `b` represent `φ` and `ψ`, then it carries the
morphism induced by `φ` and `ψ` to the class of `homMap X a b`. -/
theorem derivedSheafHomModelIso_hom_naturality [I.IsKInjective] [I'.IsKInjective]
    (eA : Q.obj A ≅ L) (eA' : Q.obj A' ≅ L') (eI : Q.obj I ≅ M) (eI' : Q.obj I' ≅ M')
    (φ : L' ⟶ L) (ψ : M ⟶ M') (a : A' ⟶ A) (b : I ⟶ I')
    (ha : Q.map a = eA'.hom ≫ φ ≫ eA.inv) (hb : Q.map b = eI.hom ≫ ψ ≫ eI'.inv) :
    (((derivedSheafHomBifunctor X).map φ.op).app M ≫
          ((derivedSheafHomBifunctor X).obj (op L')).map ψ) ≫
        (derivedSheafHomModelIso X eA' eI').hom =
      (derivedSheafHomModelIso X eA eI).hom ≫ Q.map (homMap X a b) := by
  simp only [derivedSheafHomModelIso, Iso.trans_hom]
  rw [← Category.assoc, derivedSheafHomObjectsModelIso_hom_naturality X eA eA' eI eI' φ ψ a b ha hb,
    Category.assoc, Category.assoc, derivedSheafHomComparison_naturality, Category.assoc]

end AlgebraicGeometry.RingedSite

end
