/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import Preliminaries.SheavesOfModules.Exactness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequence

/-!
# The Mayer–Vietoris sequence of homomorphisms in the derived category

Let `j_Y : Y ⟶ X`, for `Y = U, V, P`, be étale morphisms of algebraic spaces over a scheme `S`, with
restriction `(-)|_Y` of modules and extension by zero `j_{Y!}`.  For `E` and `F` in `D(𝒪_X)`, a
distinguished triangle

`j_{P!}E|_P ⟶ j_{U!}E|_U ⊕ j_{V!}E|_V ⟶ E ⟶ (j_{P!}E|_P)[1]`

gives the long exact sequence

`⋯ ⟶ Ext⁻¹(E|_P, F|_P) ⟶ Hom(E, F) ⟶ Hom(E|_U, F|_U) ⊕ Hom(E|_V, F|_V) ⟶ Hom(E|_P, F|_P) ⟶ ⋯`.

## Main definitions

* `CategoryTheory.Adjunction.shiftedHomMapDerivedCategoryEquiv`: `Hom(j_!A, F[n]) ≃ Hom(A, j^*F[n])`

## Main results

* `CategoryTheory.exists_mayerVietoris_shiftedHom_longExactSequence`: for three adjunctions between
  exact functors of abelian categories
* `AlgebraicGeometry.Space.exists_mayerVietoris_derivedHom_longExactSequence`: for three étale
  morphisms
* `AlgebraicGeometry.Space.exists_mayerVietoris_derivedHom_longExactSequence_of_square`: for an
  elementary distinguished square

## References

* [Stacks Project, Tag 08H9](https://stacks.math.columbia.edu/tag/08H9)
* [Stacks Project, Tag 08GV](https://stacks.math.columbia.edu/tag/08GV)
* [Stacks Project, Tag 08FJ](https://stacks.math.columbia.edu/tag/08FJ)
* [Stacks Project, Tag 0149](https://stacks.math.columbia.edu/tag/0149)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace CategoryTheory

attribute [local instance] HasDerivedCategory.standard

section Transport

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A distinguished triangle `Y_P ⟶ Y_U ⊞ Y_V ⟶ E ⟶ Y_P⟦1⟧` stays distinguished when its first three
terms are replaced by isomorphic ones. -/
theorem mem_distTriang_biprod_of_iso {YP YU YV ZP ZU ZV T E : C}
    [HasBinaryBiproduct YU YV] [HasBinaryBiproduct ZU ZV] (iP : YP ≅ ZP) (iU : YU ≅ ZU)
    (iV : YV ≅ ZV) (a : YP ⟶ YU) (b : YP ⟶ YV) (cU : YU ⟶ T) (cV : YV ⟶ T) (g : T ⟶ E)
    (d : E ⟶ YP⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (biprod.lift a b) (biprod.desc cU cV ≫ g) d ∈ distTriang C) :
    Triangle.mk (biprod.lift (iP.inv ≫ a ≫ iU.hom) (iP.inv ≫ b ≫ iV.hom))
      (biprod.desc (iU.inv ≫ cU ≫ g) (iV.inv ≫ cV ≫ g))
      (d ≫ (shiftFunctor C (1 : ℤ)).map iP.hom) ∈ distTriang C := by
  refine isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ iP.symm
    (biprod.mapIso iU.symm iV.symm) (Iso.refl E) ?_ ?_ ?_)
  · refine biprod.hom_ext _ _ ?_ ?_ <;> simp
  · refine biprod.hom_ext' _ _ ?_ ?_ <;> simp
  · simp [← Functor.map_comp]

end Transport

section Derived

variable {AX : Type*} [Category* AX] [Abelian AX] [HasDerivedCategory AX]
  {AU : Type*} [Category* AU] [Abelian AU] [HasDerivedCategory AU]
  {AV : Type*} [Category* AV] [Abelian AV] [HasDerivedCategory AV]
  {AP : Type*} [Category* AP] [Abelian AP] [HasDerivedCategory AP]
  {rU : AX ⥤ AU} {shriekU : AU ⥤ AX} {rV : AX ⥤ AV} {shriekV : AV ⥤ AX}
  {rP : AX ⥤ AP} {shriekP : AP ⥤ AX}
  [rU.Additive] [PreservesFiniteLimits rU] [PreservesFiniteColimits rU]
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [rV.Additive] [PreservesFiniteLimits rV] [PreservesFiniteColimits rV]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [rP.Additive] [PreservesFiniteLimits rP] [PreservesFiniteColimits rP]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

/-- For an adjunction `j_! ⊣ j^*` between exact functors of abelian categories, the morphisms
`j_!A ⟶ F⟦n⟧` in the derived category are the morphisms `A ⟶ (j^*F)⟦n⟧`. -/
def Adjunction.shiftedHomMapDerivedCategoryEquiv (adj : shriekU ⊣ rU)
    (A : DerivedCategory AU) (F : DerivedCategory AX) (n : ℤ) :
    (shriekU.mapDerivedCategory.obj A ⟶ F⟦n⟧) ≃+
      (A ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) :=
  (adj.mapDerivedCategory.homAddEquiv A (F⟦n⟧)).trans
    (DCAG.ExtensionByZero.postcompAddEquiv _ ((rU.mapDerivedCategory.commShiftIso n).app F))

/-- The equivalences `Adjunction.shiftedHomMapDerivedCategoryEquiv` of two adjunctions, taken
together. -/
private def shiftedHomMapDerivedCategoryPairEquiv (adjU : shriekU ⊣ rU) (adjV : shriekV ⊣ rV)
    (E F : DerivedCategory AX) (n : ℤ) :
    ((shriekU.mapDerivedCategory.obj (rU.mapDerivedCategory.obj E) ⟶ F⟦n⟧) ×
        (shriekV.mapDerivedCategory.obj (rV.mapDerivedCategory.obj E) ⟶ F⟦n⟧)) ≃+
      ((rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) ×
        (rV.mapDerivedCategory.obj E ⟶ (rV.mapDerivedCategory.obj F)⟦n⟧)) :=
  (adjU.shiftedHomMapDerivedCategoryEquiv (rU.mapDerivedCategory.obj E) F n).prodCongr
    (adjV.shiftedHomMapDerivedCategoryEquiv (rV.mapDerivedCategory.obj E) F n)

/-- Let `j_{Y!} ⊣ j_Y^*`, for `Y = U, V, P`, be adjunctions between exact functors, and let

`j_{P!}P^*E ⟶ j_{U!}U^*E ⊕ j_{V!}V^*E ⟶ E ⟶ (j_{P!}P^*E)[1]`

be a distinguished triangle.  Then there is a long exact sequence

`⋯ ⟶ Ext⁻¹(P^*E, P^*F) ⟶ Hom(E, F) ⟶ Hom(U^*E, U^*F) ⊕ Hom(V^*E, V^*F) ⟶ Hom(P^*E, P^*F) ⟶ ⋯`. -/
theorem exists_mayerVietoris_shiftedHom_longExactSequence (adjU : shriekU ⊣ rU)
    (adjV : shriekV ⊣ rV) (adjP : shriekP ⊣ rP) (E F : DerivedCategory AX)
    (a : shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E) ⟶
      shriekU.mapDerivedCategory.obj (rU.mapDerivedCategory.obj E))
    (b : shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E) ⟶
      shriekV.mapDerivedCategory.obj (rV.mapDerivedCategory.obj E))
    (cU : shriekU.mapDerivedCategory.obj (rU.mapDerivedCategory.obj E) ⟶ E)
    (cV : shriekV.mapDerivedCategory.obj (rV.mapDerivedCategory.obj E) ⟶ E)
    (d : E ⟶ (shriekP.mapDerivedCategory.obj (rP.mapDerivedCategory.obj E))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (biprod.lift a b) (biprod.desc cU cV) d ∈
      distTriang (DerivedCategory AX)) :
    ∃ (restriction : ∀ n : ℤ, (E ⟶ F⟦n⟧) →+
          ((rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) ×
            (rV.mapDerivedCategory.obj E ⟶ (rV.mapDerivedCategory.obj F)⟦n⟧)))
      (difference : ∀ n : ℤ,
        ((rU.mapDerivedCategory.obj E ⟶ (rU.mapDerivedCategory.obj F)⟦n⟧) ×
            (rV.mapDerivedCategory.obj E ⟶ (rV.mapDerivedCategory.obj F)⟦n⟧)) →+
          (rP.mapDerivedCategory.obj E ⟶ (rP.mapDerivedCategory.obj F)⟦n⟧))
      (boundary : ∀ n : ℤ,
        (rP.mapDerivedCategory.obj E ⟶ (rP.mapDerivedCategory.obj F)⟦n⟧) →+
          (E ⟶ F⟦n + 1⟧)),
      ∀ n : ℤ, Function.Exact (restriction n) (difference n) ∧
        Function.Exact (difference n) (boundary n) ∧
        Function.Exact (boundary n) (restriction (n + 1)) := by
  refine ⟨fun n ↦ ((shiftedHomMapDerivedCategoryPairEquiv adjU adjV E F n) : _ →+ _).comp
      (shiftedHomRestriction cU cV F n),
    fun n ↦ ((adjP.shiftedHomMapDerivedCategoryEquiv
        (rP.mapDerivedCategory.obj E) F n) : _ →+ _).comp
      ((shiftedHomDifference a b F n).comp
        (((shiftedHomMapDerivedCategoryPairEquiv adjU adjV E F n).symm : _ →+ _))),
    fun n ↦ (biprodTriangleShiftedHomδ a b cU cV d F n (n + 1) rfl).comp
      ((adjP.shiftedHomMapDerivedCategoryEquiv
        (rP.mapDerivedCategory.obj E) F n).symm : _ →+ _),
    fun n ↦ ⟨?_, ?_, ?_⟩⟩
  · refine Function.Exact.of_ladder_addEquiv_of_exact' (AddEquiv.refl _)
      (shiftedHomMapDerivedCategoryPairEquiv adjU adjV E F n).symm
      (adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n).symm ?_ ?_
      (exact_shiftedHomRestriction_shiftedHomDifference a b cU cV d hT F n) <;>
      exact AddMonoidHom.ext fun _ ↦ by simp
  · refine Function.Exact.of_ladder_addEquiv_of_exact'
      (shiftedHomMapDerivedCategoryPairEquiv adjU adjV E F n).symm
      (adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n).symm
      (AddEquiv.refl _) ?_ ?_
      (exact_shiftedHomDifference_biprodTriangleShiftedHomδ a b cU cV d hT F n (n + 1) rfl) <;>
      exact AddMonoidHom.ext fun _ ↦ by simp
  · refine Function.Exact.of_ladder_addEquiv_of_exact'
      (adjP.shiftedHomMapDerivedCategoryEquiv (rP.mapDerivedCategory.obj E) F n).symm
      (AddEquiv.refl _)
      (shiftedHomMapDerivedCategoryPairEquiv adjU adjV E F (n + 1)).symm ?_ ?_
      (exact_biprodTriangleShiftedHomδ_shiftedHomRestriction a b cU cV d hT F n (n + 1) rfl) <;>
      exact AddMonoidHom.ext fun _ ↦ by simp

end Derived

end CategoryTheory

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Etale

variable {X U V P : AlgebraicSpaces B S hS}
  (jU : U ⟶ X) (hjU : IsEtale B S hS jU.hom)
  (jV : V ⟶ X) (hjV : IsEtale B S hS jV.hom)
  (jP : P ⟶ X) (hjP : IsEtale B S hS jP.hom)
  {shriekU : Modules.{u, u} B S hS U.1 U.2 ⥤ Modules.{u, u} B S hS X.1 X.2}
  {shriekV : Modules.{u, u} B S hS V.1 V.2 ⥤ Modules.{u, u} B S hS X.1 X.2}
  {shriekP : Modules.{u, u} B S hS P.1 P.2 ⥤ Modules.{u, u} B S hS X.1 X.2}
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

/-- Let `j_Y : Y ⟶ X`, for `Y = U, V, P`, be étale morphisms of algebraic spaces over a scheme `S`,
and let

`j_{P!}E|_P ⟶ j_{U!}E|_U ⊕ j_{V!}E|_V ⟶ E ⟶ (j_{P!}E|_P)[1]`

be a distinguished triangle in `D(𝒪_X)`.  Then there is a long exact sequence

`⋯ ⟶ Ext⁻¹(E|_P, F|_P) ⟶ Hom(E, F) ⟶ Hom(E|_U, F|_U) ⊕ Hom(E|_V, F|_V) ⟶ Hom(E|_P, F|_P) ⟶ ⋯`. -/
theorem exists_mayerVietoris_derivedHom_longExactSequence
    (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS jU hjU)
    (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS jV hjV)
    (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS jP hjP)
    (E F : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (a : shriekP.mapDerivedCategory.obj
          ((etaleModulePullback.{u, u} B S hS jP hjP).mapDerivedCategory.obj E) ⟶
        shriekU.mapDerivedCategory.obj
          ((etaleModulePullback.{u, u} B S hS jU hjU).mapDerivedCategory.obj E))
    (b : shriekP.mapDerivedCategory.obj
          ((etaleModulePullback.{u, u} B S hS jP hjP).mapDerivedCategory.obj E) ⟶
        shriekV.mapDerivedCategory.obj
          ((etaleModulePullback.{u, u} B S hS jV hjV).mapDerivedCategory.obj E))
    (cU : shriekU.mapDerivedCategory.obj
      ((etaleModulePullback.{u, u} B S hS jU hjU).mapDerivedCategory.obj E) ⟶ E)
    (cV : shriekV.mapDerivedCategory.obj
      ((etaleModulePullback.{u, u} B S hS jV hjV).mapDerivedCategory.obj E) ⟶ E)
    (d : E ⟶ (shriekP.mapDerivedCategory.obj
      ((etaleModulePullback.{u, u} B S hS jP hjP).mapDerivedCategory.obj E))⟦(1 : ℤ)⟧)
    (hT : Triangle.mk (biprod.lift a b) (biprod.desc cU cV) d ∈
      distTriang (DerivedCategory (Modules.{u, u} B S hS X.1 X.2))) :
    ∃ (restriction : ∀ n : ℤ, (E ⟶ F⟦n⟧) →+
          (((etaleModulePullback.{u, u} B S hS jU hjU).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS jU hjU).mapDerivedCategory.obj F)⟦n⟧) ×
            ((etaleModulePullback.{u, u} B S hS jV hjV).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS jV hjV).mapDerivedCategory.obj F)⟦n⟧)))
      (difference : ∀ n : ℤ,
        (((etaleModulePullback.{u, u} B S hS jU hjU).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS jU hjU).mapDerivedCategory.obj F)⟦n⟧) ×
            ((etaleModulePullback.{u, u} B S hS jV hjV).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS jV hjV).mapDerivedCategory.obj F)⟦n⟧)) →+
          ((etaleModulePullback.{u, u} B S hS jP hjP).mapDerivedCategory.obj E ⟶
            ((etaleModulePullback.{u, u} B S hS jP hjP).mapDerivedCategory.obj F)⟦n⟧))
      (boundary : ∀ n : ℤ,
        ((etaleModulePullback.{u, u} B S hS jP hjP).mapDerivedCategory.obj E ⟶
            ((etaleModulePullback.{u, u} B S hS jP hjP).mapDerivedCategory.obj F)⟦n⟧) →+
          (E ⟶ F⟦n + 1⟧)),
      ∀ n : ℤ, Function.Exact (restriction n) (difference n) ∧
        Function.Exact (difference n) (boundary n) ∧
        Function.Exact (boundary n) (restriction (n + 1)) :=
  exists_mayerVietoris_shiftedHom_longExactSequence adjU adjV adjP E F a b cU cV d hT

end Etale

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  [HasSheafify (smallEtaleRingedSite B S hS W.1 W.2).J AddCommGrpCat.{u}]
  [(smallEtaleRingedSite B S hS W.1 W.2).J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {shriekU : Modules.{u, u} B S hS (edsOpen B S hS hsq).1 (edsOpen B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekV : Modules.{u, u} B S hS (edsEtale B S hS hsq).1 (edsEtale B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  {shriekP : Modules.{u, u} B S hS (edsInter B S hS hsq).1 (edsInter B S hS hsq).2 ⥤
    Modules.{u, u} B S hS W.1 W.2}
  (adjU : shriekU ⊣ etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
    (isEtale_edsOpenHom B S hS hsq))
  (adjV : shriekV ⊣ etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
    (isEtale_edsEtaleHom B S hS hsq))
  (adjP : shriekP ⊣ etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq))
  [shriekU.Additive] [PreservesFiniteLimits shriekU] [PreservesFiniteColimits shriekU]
  [shriekV.Additive] [PreservesFiniteLimits shriekV] [PreservesFiniteColimits shriekV]
  [shriekP.Additive] [PreservesFiniteLimits shriekP] [PreservesFiniteColimits shriekP]

include adjP in
/-- Let `(U ⊆ X, V ⟶ X)` be an elementary distinguished square of algebraic spaces over a scheme
`S`, and let `P = U ×_X V`.  Suppose that the sequence

`0 ⟶ j_{P!}F|_P ⟶ j_{U!}F|_U ⊕ j_{V!}F|_V ⟶ F ⟶ 0`

is short exact for every `𝒪_X`-module `F`.  Then for `E` and `F` in `D(𝒪_X)` there is a long exact
sequence

`⋯ ⟶ Ext⁻¹(E|_P, F|_P) ⟶ Hom(E, F) ⟶ Hom(E|_U, F|_U) ⊕ Hom(E|_V, F|_V) ⟶ Hom(E|_P, F|_P) ⟶ ⋯`. -/
theorem exists_mayerVietoris_derivedHom_longExactSequence_of_square
    (a : etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
        etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq) ⋙ shriekU)
    (b : etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq) ⋙ shriekP ⟶
        etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq) ⋙ shriekV)
    (hzero : ∀ M, biprod.lift (a.app M) (-(b.app M)) ≫
      biprod.desc (adjU.counit.app M) (adjV.counit.app M) = 0)
    (hMV : ∀ M, (ShortComplex.mk (biprod.lift (a.app M) (-(b.app M)))
      (biprod.desc (adjU.counit.app M) (adjV.counit.app M)) (hzero M)).ShortExact)
    (E F : DerivedCategory (Modules.{u, u} B S hS W.1 W.2)) :
    ∃ (restriction : ∀ n : ℤ, (E ⟶ F⟦n⟧) →+
          (((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
                (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
                (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) ×
            ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
                (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
                (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧)))
      (difference : ∀ n : ℤ,
        (((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
                (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
                (isEtale_edsOpenHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) ×
            ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
                (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj E ⟶
              ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
                (isEtale_edsEtaleHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧)) →+
          ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
              (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E ⟶
            ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
              (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧))
      (boundary : ∀ n : ℤ,
        ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
              (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj E ⟶
            ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
              (isEtale_edsInterHom B S hS hsq)).mapDerivedCategory.obj F)⟦n⟧) →+
          (E ⟶ F⟦n + 1⟧)),
      ∀ n : ℤ, Function.Exact (restriction n) (difference n) ∧
        Function.Exact (difference n) (boundary n) ∧
        Function.Exact (boundary n) (restriction (n + 1)) := by
  have hT := mem_distTriang_mayerVietoris B S hS hsq adjU adjV a b hzero hMV E
  obtain ⟨δ, hδ⟩ := hT
  exact exists_mayerVietoris_derivedHom_longExactSequence B S hS
    (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
    (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
    (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq) adjU adjV adjP E F _ _ _ _ _
    (mem_distTriang_biprod_of_iso
      ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
        (edsInterHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)) shriekP).app E)
      ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
        (edsOpenHom B S hS hsq) (isEtale_edsOpenHom B S hS hsq)) shriekU).app E)
      ((Functor.mapDerivedCategoryComp (etaleModulePullback.{u, u} B S hS
        (edsEtaleHom B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)) shriekV).app E)
      _ _ _ _ _ δ hδ)

end Square

end AlgebraicGeometry.Space
