/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/MayerVietorisRestrictComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompJoin
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.MayerVietorisGlueing
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local

/-!
# Two isomorphisms between iterated étale restriction and restriction along the composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be étale morphisms of algebraic spaces.  The restriction of modules
along `g` and then along `f` is the restriction along `f ≫ g`, by
`AlgebraicGeometry.Space.etaleModulePullbackComp` and by
`AlgebraicGeometry.Space.etaleModulePullbackFactorIso`.  The two isomorphisms are equal.

## Main results

* `AlgebraicGeometry.Space.etaleModulePullbackFactorIso_eq_etaleModulePullbackComp`,
  `AlgebraicGeometry.Space.etaleModulePullbackFactorIso_eq`
* `AlgebraicGeometry.Space.edsRestrictCompOpen_eq_edsFactorIsoOpen`,
  `AlgebraicGeometry.Space.edsRestrictCompEtale_eq_edsFactorIsoEtale`: the case of an elementary
  distinguished square.
* `AlgebraicGeometry.Space.edsDerivedRestrictCompOpen_eq`,
  `AlgebraicGeometry.Space.edsDerivedRestrictCompEtale_eq`: the same on derived categories.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
-/

@[expose] public noncomputable section

open CategoryTheory Category Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Factor

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphisms `etaleModulePullbackFactorIso` and `etaleModulePullbackComp` between the
iterated restriction and the restriction along `f ≫ g` are equal. -/
theorem etaleModulePullbackFactorIso_eq_etaleModulePullbackComp (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsEtale B S hS f.hom) (hg : IsEtale B S hS g.hom)
    (hfg : IsEtale B S hS (f ≫ g).hom) :
    etaleModulePullbackFactorIso B S hS f g hf hg rfl hfg =
      etaleModulePullbackComp B S hS f g hf hg hfg := by
  have h1 : Functor.whiskerLeft (modulePullback B S hS g)
        (modulePullbackIsoEtaleModulePullback B S hS f hf).inv ≫
      Functor.whiskerLeft (modulePullback B S hS g)
        (modulePullbackIsoEtaleModulePullback B S hS f hf).hom = 𝟙 _ := by
    rw [← Functor.whiskerLeft_comp, Iso.inv_hom_id, Functor.whiskerLeft_id']
  have h2 : Functor.whiskerRight (modulePullbackIsoEtaleModulePullback B S hS g hg).inv
        (etaleModulePullback.{u, u} B S hS f hf) ≫
      Functor.whiskerRight (modulePullbackIsoEtaleModulePullback B S hS g hg).hom
        (etaleModulePullback.{u, u} B S hS f hf) = 𝟙 _ := by
    rw [← Functor.whiskerRight_comp, Iso.inv_hom_id, Functor.whiskerRight_id']
  apply Iso.ext
  change (Functor.isoWhiskerRight (modulePullbackIsoEtaleModulePullback B S hS g hg).symm
          (etaleModulePullback.{u, u} B S hS f hf) ≪≫
        Functor.isoWhiskerLeft (modulePullback B S hS g)
          (modulePullbackIsoEtaleModulePullback B S hS f hf).symm ≪≫
        modulePullbackCompIso B S hS f g ≪≫
        modulePullbackIsoEtaleModulePullback B S hS (f ≫ g) hfg).hom = _
  simp only [Iso.trans_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
    Iso.symm_hom]
  rw [modulePullbackCompIso_hom_comp_etaleRestriction B S hS f g hf hg hfg,
    ← assoc (Functor.whiskerLeft (modulePullback B S hS g)
      (modulePullbackIsoEtaleModulePullback B S hS f hf).inv),
    h1, id_comp, ← assoc, h2, id_comp]

/-- Let `f ≫ g = k`.  The isomorphism `etaleModulePullbackFactorIso` is `etaleModulePullbackComp`
followed by the isomorphism of the restrictions along equal morphisms. -/
theorem etaleModulePullbackFactorIso_eq (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : IsEtale B S hS f.hom) (hg : IsEtale B S hS g.hom)
    (hfg : IsEtale B S hS (f ≫ g).hom) {k : X ⟶ Z} (hk : f ≫ g = k)
    (hk' : IsEtale B S hS k.hom) :
    etaleModulePullbackFactorIso B S hS f g hf hg hk hk' =
      etaleModulePullbackComp B S hS f g hf hg hfg ≪≫
        etaleModulePullbackCongr B S hS hfg hk' hk := by
  subst hk
  obtain rfl : hk' = hfg := proof_irrel hk' hfg
  refine (etaleModulePullbackFactorIso_eq_etaleModulePullbackComp B S hS f g hf hg hk').trans ?_
  exact (Iso.trans_refl _).symm

end Factor

section Square

attribute [local instance] HasDerivedCategory.standard etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {W : AlgebraicSpaces B S hS} {Ve : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : Ve ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)

/-- The two isomorphisms between restriction to `U` and then to `U ×_X V` and restriction to `U ×_X
V` are equal. -/
theorem edsRestrictCompOpen_eq_edsFactorIsoOpen :
    edsRestrictCompOpen B S hS hsq = edsFactorIsoOpen B S hS hsq :=
  (etaleModulePullbackFactorIso_eq_etaleModulePullbackComp B S hS (edsFst B S hS hsq)
    (edsOpenHom B S hS hsq) (isEtale_edsFst B S hS hsq) (isEtale_edsOpenHom B S hS hsq)
    (isEtale_edsInterHom B S hS hsq)).symm

/-- The two isomorphisms between restriction to `V` and then to `U ×_X V` and restriction to `U ×_X
V` are equal. -/
theorem edsRestrictCompEtale_eq_edsFactorIsoEtale :
    edsRestrictCompEtale B S hS hsq = edsFactorIsoEtale B S hS hsq :=
  (etaleModulePullbackFactorIso_eq B S hS (edsSnd B S hS hsq) (edsEtaleHom B S hS hsq)
    (isEtale_edsSnd B S hS hsq) (isEtale_edsEtaleHom B S hS hsq)
    (isEtale_comp B S hS (isEtale_edsSnd B S hS hsq) (isEtale_edsEtaleHom B S hS hsq))
    (edsSnd_comp_edsEtaleHom B S hS hsq) (isEtale_edsInterHom B S hS hsq)).symm

/-- On derived categories, the two isomorphisms between restriction to `U` and then to `U ×_X V` and
restriction to `U ×_X V` are equal. -/
theorem edsDerivedRestrictCompOpen_eq :
    (Functor.mapDerivedCategoryComp (edsRestrictOpen B S hS hsq)
          (edsRestrictFst B S hS hsq)).symm ≪≫
        asIso (NatTrans.mapDerivedCategory (edsFactorIsoOpen B S hS hsq).hom) =
      edsDerivedRestrictCompOpen B S hS hsq :=
  by rw [← edsRestrictCompOpen_eq_edsFactorIsoOpen]; rfl

/-- On derived categories, the two isomorphisms between restriction to `V` and then to `U ×_X V` and
restriction to `U ×_X V` are equal. -/
theorem edsDerivedRestrictCompEtale_eq :
    (Functor.mapDerivedCategoryComp (edsRestrictEtale B S hS hsq)
          (edsRestrictSnd B S hS hsq)).symm ≪≫
        asIso (NatTrans.mapDerivedCategory (edsFactorIsoEtale B S hS hsq).hom) =
      edsDerivedRestrictCompEtale B S hS hsq :=
  by rw [← edsRestrictCompEtale_eq_edsFactorIsoEtale]; rfl

end Square

end AlgebraicGeometry.Space
