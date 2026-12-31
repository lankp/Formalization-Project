/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/
DerivedPullbackCompositionAgree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import Mathlib.RingTheory.Etale.Finite

/-!
# Two constructions of the composition isomorphism of derived pullbacks

The isomorphism `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` for morphisms of algebraic spaces is constructed from the
direct images of modules and from the isomorphism of small étale ringed topoi. The two agree, since
both come from the same isomorphism of sheaves of sets.

## Main results

* `AlgebraicGeometry.Space.pushforwardModulesCompTransport_eq_compTwoIso`,
  `AlgebraicGeometry.Space.pullbackModulesCompTransport_eq_compTwoIso`: the isomorphisms for direct
  images and pullbacks of modules agree.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq`: those for derived pullbacks
  agree.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackCompIso_eq_canonical_iso`,
  `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackSquareIso_eq_canonical_iso`: they are
  those of `DerivedPullbackComposition.canonical`.

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]

/-- Let `F ⊣ G` and `F' ⊣ G'` be adjunctions and `e : G ≅ G'`. The isomorphism `F ≅ F'` constructed
with the right adjoint `G'` is the one constructed with `G`. -/
theorem leftAdjointUniq_ofNatIsoRight_eq_ofNatIsoRight_symm {F F' : C ⥤ D} {G G' : D ⥤ C}
    (adj1 : F ⊣ G) (adj2 : F' ⊣ G') (e : G ≅ G') :
    leftAdjointUniq (adj1.ofNatIsoRight e) adj2 =
      leftAdjointUniq adj1 (adj2.ofNatIsoRight e.symm) := by
  ext x
  apply (adj1.homEquiv _ _).injective
  rw [homEquiv_leftAdjointUniq_hom_app]
  have h := homEquiv_leftAdjointUniq_hom_app (adj1.ofNatIsoRight e) adj2 x
  simp only [ofNatIsoRight, Adjunction.homEquiv_unit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Iso.symm_hom] at h ⊢
  rw [← h, Category.assoc, Category.assoc, ← e.hom.naturality_assoc, Iso.hom_inv_id_app,
    Category.comp_id]

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism of direct images of modules along a composite is that of the isomorphism of
small étale ringed topoi. -/
theorem pushforwardModulesCompTransport_eq_compTwoIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    pushforwardModulesCompTransport B S hS f g =
      (smallEtaleRingedToposHomCompTwoIso B S hS f g).pushforwardModulesIso := by
  refine Iso.ext (NatTrans.ext (funext fun M => ?_))
  apply DCAG.Sheaves.RingedToposModules.hom_ext_moduleSheafFunctor
  rfl

/-- The isomorphism of pullbacks of modules along a composite is that of the isomorphism of small
étale ringed topoi. -/
theorem pullbackModulesCompTransport_eq_compTwoIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullbackModulesCompTransport B S hS f g =
      (smallEtaleRingedToposHomCompTwoIso B S hS f g).pullbackModulesIso := by
  unfold pullbackModulesCompTransport RingedToposHom.TwoIso.pullbackModulesIso
  rw [Adjunction.leftAdjointUniq_ofNatIsoRight_eq_ofNatIsoRight_symm,
    pushforwardModulesCompTransport_eq_compTwoIso]

/-- The isomorphism of derived pullbacks along a composite given by the isomorphism of small étale
ringed topoi is that given by its isomorphism of pullbacks of modules. -/
private theorem derivedPullbackIsoOfPullbackModulesIso_compTwoIso (f : X ⟶ Y) (g : Y ⟶ Z) :
    derivedPullbackIsoOfPullbackModulesIso
        (smallEtaleRingedToposHomCompTwoIso B S hS f g).pullbackModulesIso =
      DCAG.Cohomology.DerivedBaseChangeOfToposHom.derivedPullbackIsoOfTwoIso
        (smallEtaleRingedToposHomCompTwoIso B S hS f g) :=
  rfl

/-- The two isomorphisms `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` are equal. -/
theorem smallEtaleDerivedModulePullbackCompIso_eq (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedModulePullbackCompIso B S hS f g =
      smallEtaleDerivedPullbackCompIsoOfTwoIso B S hS f g := by
  rw [smallEtaleDerivedModulePullbackCompIso, smallEtaleDerivedPullbackCompIsoOfTwoIso,
    ← derivedPullbackIsoOfPullbackModulesIso_compTwoIso, pullbackModulesCompTransport_eq_compTwoIso]

/-- The isomorphism `Lf^* ∘ Lg^* ≅ L(g ∘ f)^*` is that of `DerivedPullbackComposition.canonical`. -/
theorem smallEtaleDerivedModulePullbackCompIso_eq_canonical_iso (f : X ⟶ Y) (g : Y ⟶ Z) :
    smallEtaleDerivedModulePullbackCompIso B S hS f g =
      (DerivedPullbackComposition.canonical B S hS).iso f g (f ≫ g) rfl := by
  rw [smallEtaleDerivedModulePullbackCompIso_eq]
  ext M
  simp [DerivedPullbackComposition.canonical, smallEtaleDerivedPullbackFactorIso]

/-- For a commutative square `f ∘ g' = g ∘ f'`, the isomorphism `L(g')^* ∘ Lf^* ≅ L(g ∘ f')^*` is
that of `DerivedPullbackComposition.canonical`. -/
theorem smallEtaleDerivedModulePullbackSquareIso_eq_canonical_iso {X' Y' : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X) (w : g' ≫ f = f' ≫ g) :
    smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w =
      (DerivedPullbackComposition.canonical B S hS).iso g' f (f' ≫ g) w :=
  congrArg (· ≪≫ smallEtaleDerivedModulePullbackCongr B S hS w)
    (smallEtaleDerivedModulePullbackCompIso_eq B S hS g' f)

end AlgebraicGeometry.Space

end
