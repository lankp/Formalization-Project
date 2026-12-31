/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.Modules.RestrictFunctorSlice

/-!
# Restriction of the derived sheaf hom along an open immersion, on representatives

For an open immersion $j \colon U \to X$ of schemes and objects $K$, $L$ of $D(\mathcal{O}_X)$
represented by a complex $A$ and a K-injective complex $I$, the isomorphism
$R\mathcal{H}om(K, L)|_U \cong R\mathcal{H}om(K|_U, L|_U)$ is the class of a map of complexes
$\mathcal{H}om^\bullet(A, I)|_U \to \mathcal{H}om^\bullet(A|_U, I|_U)$.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.restrictHomComplexMap`: the map of complexes.

## Main results

* `AlgebraicGeometry.Scheme.Hom.restrictTransportDerivedSheafHomIso_hom_comp_modelIso`: the
  isomorphism is its class; `AlgebraicGeometry.Scheme.Hom.restrictHomComplexModelIso_hom_comp` is
  the same from the side of the complexes.

## References

* [Stacks, Tags 08DL, 08FI]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.SheafOfModules (ringedSite)
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X U : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

/-- Restriction along an open immersion on complexes of modules, for
`AlgebraicGeometry.Scheme.Hom.restrictTransport`.  It is an abbreviation so that the lemmas on
`CategoryTheory.Functor.mapHomologicalComplex` apply. -/
abbrev restrictTransportComplex :
    CochainComplex (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O)) ℤ ⥤
      CochainComplex (SheafOfModules.{u} (ringSheaf (ringedSite U.sheaf).O)) ℤ :=
  j.restrictTransport.mapHomologicalComplex (ComplexShape.up ℤ)

variable (A I : CochainComplex (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O)) ℤ)

/-- The restriction of a K-injective complex along an open immersion is K-injective
([Stacks, Tag 08FI]). -/
instance instIsKInjectiveRestrictTransportComplex [I.IsKInjective] :
    CochainComplex.IsKInjective (j.restrictTransportComplex.obj I) :=
  j.isKInjective_restrictTransport I

/-- For an open immersion $j \colon U \to X$, the map of complexes
$\mathcal{H}om^\bullet(A, I)|_U \to \mathcal{H}om^\bullet(A|_U, I|_U)$. -/
def restrictHomComplexMap :
    j.restrictTransportComplex.obj (RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).obj ⟶
      (RingedSite.sheafHomComplex (ringedSite U.sheaf) (j.restrictTransportComplex.obj A)
        (j.restrictTransportComplex.obj I)).obj :=
  (RingedSite.pushforwardSheafHomComplexIso (X := ringedSite X.sheaf) (Y := ringedSite U.sheaf)
    j.siteFunctor j.siteRingHom A I).hom

/-- On local homogeneous cochains the map `AlgebraicGeometry.Scheme.Hom.restrictHomComplexMap` is
the identity: a section $s$ of $\mathcal{H}om^\bullet(A, I)$ over $j(W)$, read as a section of
$\mathcal{H}om^\bullet(A|_U, I|_U)$ over $W$, carries a local section $x$ of $A$ to $s(x)$. -/
theorem restrictHomComplexMap_apply (W : U.Opens) (n p q : ℤ) (hpq : p + n = q)
    (s : ((RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).obj.X n).val.obj (op (j ''ᵁ W)))
    {Z : U.Opens} (g : Z ⟶ W) (x : (A.X p).val.obj (op (j ''ᵁ Z))) :
    ((AddCommGrpCat.Hom.hom (((RingedSite.sheafHomComplex (ringedSite U.sheaf)
        (j.restrictTransportComplex.obj A)
        (j.restrictTransportComplex.obj I)).sectionsIso W).hom.f n)
      (((j.restrictHomComplexMap A I).f n).val.app (op W) s)).v p q hpq).val.app
          (op (Over.mk g)) x =
    ((AddCommGrpCat.Hom.hom (((RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).sectionsIso
      (j ''ᵁ W)).hom.f n) s).v p q hpq).val.app (op (Over.mk (j.opensFunctor.map g))) x :=
  RingedSite.pushforwardSheafHomComplexIso_apply (X := ringedSite X.sheaf) (Y := ringedSite U.sheaf)
    j.siteFunctor j.siteRingHom A I W n p q hpq s g x

variable {A I} [I.IsKInjective]
  {K L : DerivedCategory (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O))}
  (eA : DerivedCategory.Q.obj A ≅ K) (eI : DerivedCategory.Q.obj I ≅ L)

/-- For representatives $A$ of $K$ and $I$ of $L$, with $I$ K-injective, the isomorphism
$R\mathcal{H}om(K, L)|_U \cong R\mathcal{H}om(K|_U, L|_U)$ is the class of
`AlgebraicGeometry.Scheme.Hom.restrictHomComplexMap`. -/
theorem restrictTransportDerivedSheafHomIso_hom_comp_modelIso :
    (j.restrictTransportDerivedSheafHomIso K L).hom ≫
        (RingedSite.derivedSheafHomModelIso (ringedSite U.sheaf)
          (j.restrictTransport.mapDerivedCategoryModelIso eA)
          (j.restrictTransport.mapDerivedCategoryModelIso eI)).hom =
      j.restrictTransport.mapDerivedCategory.map
          (RingedSite.derivedSheafHomModelIso (ringedSite X.sheaf) eA eI).hom ≫
        j.restrictTransport.mapDerivedCategoryFactors.hom.app _ ≫
          DerivedCategory.Q.map (j.restrictHomComplexMap A I) :=
  have : PreservesFiniteLimits (SheafOfModules.pushforward.{u} j.siteRingHom) :=
    instPreservesFiniteLimitsRestrictTransport j
  have : PreservesFiniteColimits (SheafOfModules.pushforward.{u} j.siteRingHom) :=
    instPreservesFiniteColimitsRestrictTransport j
  have : ((RingedSite.pushforwardComplex (X := ringedSite X.sheaf) (Y := ringedSite U.sheaf)
      j.siteFunctor j.siteRingHom).obj I).IsKInjective := j.isKInjective_restrictTransport I
  RingedSite.pushforwardDerivedSheafHomIso_hom_comp_modelIso (X := ringedSite X.sheaf)
    (Y := ringedSite U.sheaf) j.siteFunctor j.siteRingHom
      (fun I _ ↦ j.isKInjective_restrictTransport I) eA eI

/-- For representatives $A$ of $K$ and $I$ of $L$, with $I$ K-injective, the restriction of the
complex $\mathcal{H}om^\bullet(A, I)$ to $U$ represents $R\mathcal{H}om(K, L)|_U$. -/
def restrictHomComplexModelIso :
    DerivedCategory.Q.obj (j.restrictTransportComplex.obj
        (RingedSite.sheafHomComplex (ringedSite X.sheaf) A I).obj) ≅
      j.restrictTransport.mapDerivedCategory.obj
        (((RingedSite.derivedSheafHomBifunctor (ringedSite X.sheaf)).obj (op K)).obj L) :=
  j.restrictTransport.mapDerivedCategoryModelIso
    (RingedSite.derivedSheafHomModelIso (ringedSite X.sheaf) eA eI).symm

/-- The isomorphism `restrictHomComplexModelIso` is the image under the restriction to $U$ of the
isomorphism of $\mathcal{H}om^\bullet(A, I)$ with $R\mathcal{H}om(K, L)$. -/
theorem restrictHomComplexModelIso_eq : j.restrictHomComplexModelIso eA eI =
    j.restrictTransport.mapDerivedCategoryModelIso
      (RingedSite.derivedSheafHomModelIso (ringedSite X.sheaf) eA eI).symm :=
  rfl

/-- The restriction to $U$ of a complex representing $K$ represents $K|_U$. -/
def restrictModelIso {A : CochainComplex (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O)) ℤ}
    {K : DerivedCategory (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O))}
    (eA : DerivedCategory.Q.obj A ≅ K) : DerivedCategory.Q.obj (j.restrictTransportComplex.obj A) ≅
      j.restrictTransport.mapDerivedCategory.obj K :=
  j.restrictTransport.mapDerivedCategoryModelIso eA

/-- The isomorphism `restrictModelIso` is that of the exact functor of restriction to $U$. -/
theorem restrictModelIso_eq
    {A : CochainComplex (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O)) ℤ}
    {K : DerivedCategory (SheafOfModules.{u} (ringSheaf (ringedSite X.sheaf).O))}
    (eA : DerivedCategory.Q.obj A ≅ K) :
    j.restrictModelIso eA = j.restrictTransport.mapDerivedCategoryModelIso eA :=
  rfl

/-- For representatives $A$ of $K$ and $I$ of $L$, with $I$ K-injective, the complex
$\mathcal{H}om^\bullet(A|_U, I|_U)$ represents $R\mathcal{H}om(K|_U, L|_U)$. -/
def restrictedHomModelIso :
    ((RingedSite.derivedSheafHomBifunctor (ringedSite U.sheaf)).obj
      (op (j.restrictTransport.mapDerivedCategory.obj K))).obj
        (j.restrictTransport.mapDerivedCategory.obj L) ≅
      DerivedCategory.Q.obj (RingedSite.sheafHomComplex (ringedSite U.sheaf)
        (j.restrictTransportComplex.obj A) (j.restrictTransportComplex.obj I)).obj :=
  RingedSite.derivedSheafHomModelIso (ringedSite U.sheaf) (j.restrictModelIso eA)
    (j.restrictModelIso eI)

/-- The isomorphism $R\mathcal{H}om(K, L)|_U \cong R\mathcal{H}om(K|_U, L|_U)$ on representatives,
from the side of the complexes. -/
theorem restrictHomComplexModelIso_hom_comp : (j.restrictHomComplexModelIso eA eI).hom ≫
      (j.restrictTransportDerivedSheafHomIso K L).hom =
    DerivedCategory.Q.map (j.restrictHomComplexMap A I) ≫
      (j.restrictedHomModelIso eA eI).inv := by
  have h := j.restrictTransportDerivedSheafHomIso_hom_comp_modelIso eA eI
  rw [Iso.eq_comp_inv, Category.assoc]
  refine (whisker_eq _ h).trans ?_
  simp only [restrictHomComplexModelIso, Functor.mapDerivedCategoryModelIso, Iso.trans_hom,
    Iso.symm_hom, Functor.mapIso_hom, Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact Iso.inv_hom_id_app_assoc _ _ _

end AlgebraicGeometry.Scheme.Hom
