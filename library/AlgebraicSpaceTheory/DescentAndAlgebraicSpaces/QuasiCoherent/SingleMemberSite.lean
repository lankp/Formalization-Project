/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/SingleMemberSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteInclusion

/-!
# The site of the charts of one étale morphism

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.SingleSite`: the category of the étale charts of
  `Y`, with the morphisms of the charts of `X` that they give by an étale morphism `g : Y ⟶ X`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.singleInclusion`: the functor from the small étale
  site of `Y` to this site.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.singleRestrictionEquivalence`: for `g` surjective,
  the modules on `X` are equivalent to those on this site.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.isSheaf_of_isSheaf_singleInclusion'`: a presheaf on
  this site whose restriction to the small étale site of `Y` is a sheaf is a sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)

/-- The one-member family attached to a single morphism of algebraic spaces, indexed by the
one-element type of the universe of the schemes. -/
abbrev singleFamily : PUnit.{u + 1} → AlgebraicSpaces B S hS := fun _ ↦ Y

/-- The one-member family of morphisms attached to a single morphism. -/
abbrev singleMap : ∀ i : PUnit.{u + 1}, singleFamily B S hS (Y := Y) i ⟶ X := fun _ ↦ g

/-- Every member of the one-member family is étale. -/
abbrev singleEtale : ∀ i, IsEtale B S hS (singleMap B S hS g i).hom := fun _ ↦ hg

/-- The site of the charts of a single étale morphism: the charts of `Y`, with the morphisms of the
induced charts of `X`. -/
abbrev SingleSite : Type (u + 1) :=
  MemberSite B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g) (singleEtale B S hS g hg)

/-- A chart of `Y`, as an object of the site of the charts of `g`. -/
abbrev singleObj (V : SmallEtale B S hS Y.1) : SingleSite B S hS g hg := ⟨PUnit.unit, V⟩

/-- A morphism of the induced charts of `X`, as a morphism of the site of the charts of `g`. -/
abbrev singleHom {V W : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj W) :
    singleObj B S hS g hg V ⟶ singleObj B S hS g hg W :=
  InducedCategory.homMk k

/-- The functor from the charts of `g` to the charts of `X`. -/
abbrev singleFunctor : SingleSite B S hS g hg ⥤ SmallEtale B S hS X.1 :=
  memberFunctor B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg)

/-- The topology of the charts of `g`, restricted from the small étale topology of `X`. -/
abbrev singleTopology : GrothendieckTopology (SingleSite B S hS g hg) :=
  memberTopology B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg)

/-- The functor from the small étale site of `Y` to the site of the charts of `g`. -/
abbrev singleInclusion : SmallEtale B S hS Y.1 ⥤ SingleSite B S hS g hg :=
  memberInclusion B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg) PUnit.unit

/-- A presheaf of abelian groups on the site of the charts of `g` is a sheaf if its restriction to
the small étale site of `Y` is. -/
theorem isSheaf_of_isSheaf_singleInclusion' (Q : (SingleSite B S hS g hg)ᵒᵖ ⥤ AddCommGrpCat.{w})
    (hQ : Presheaf.IsSheaf (SmallEtale.topology B S hS Y.1)
      ((singleInclusion B S hS g hg).op ⋙ Q)) :
    Presheaf.IsSheaf (singleTopology B S hS g hg) Q :=
  isSheaf_of_forall_memberInclusion B S hS _ _ _ Q fun _ ↦ hQ

/-- The charts of a surjective étale morphism are cover dense in the small étale site of the
target. -/
theorem isCoverDense_singleFunctor
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ Y.1) (fun _ ↦ g.hom)) :
    (singleFunctor B S hS g hg).IsCoverDense (SmallEtale.topology B S hS X.1) :=
  isCoverDense_memberFunctor B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg)
    (hcov.reindex B S hS (σ := fun _ : PUnit.{u + 1} ↦ ()) fun _ ↦ ⟨PUnit.unit, rfl⟩)

section CoverDense

variable [(singleFunctor B S hS g hg).IsCoverDense (SmallEtale.topology B S hS X.1)]

/-- The structure sheaf of `X`, read on the charts of `g`. -/
abbrev singleRing : Sheaf (singleTopology B S hS g hg) RingCat.{u} :=
  memberRing B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg)

/-- Restriction of `𝒪_X`-modules to the charts of `g`. -/
abbrev singleRestriction :
    Modules.{u, u} B S hS X.1 X.2 ⥤ SheafOfModules.{u} (singleRing B S hS g hg) :=
  memberRestriction B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg)

/-- The Comparison Lemma for the charts of one surjective étale morphism. Restriction of
`𝒪_X`-modules to the charts of `Y` is an equivalence onto the modules over the restricted structure
sheaf. -/
def singleRestrictionEquivalence :
    Modules.{u, u} B S hS X.1 X.2 ≌ SheafOfModules.{u} (singleRing B S hS g hg) :=
  memberRestrictionEquivalence B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg)

/-- Restriction of `𝒪_X`-modules to the charts of `g` is an equivalence. -/
instance isEquivalence_singleRestriction : (singleRestriction B S hS g hg).IsEquivalence :=
  isEquivalence_memberRestriction B S hS (singleFamily B S hS (Y := Y)) (singleMap B S hS g)
    (singleEtale B S hS g hg)

end CoverDense

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
