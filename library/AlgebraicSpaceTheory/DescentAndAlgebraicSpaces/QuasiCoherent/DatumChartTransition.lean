/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/DatumChartTransition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleCanonicalDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.FullyFaithful
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PairChartNaturality

/-!
# Pullbacks of the transition isomorphisms of a descent datum

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionHom`: the pullback of a transition
  isomorphism to an algebraic space over `Yᵢ ×_X Yⱼ`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSectInv_restrict`: the identification of
  sections of a pullback along an étale morphism commutes with restriction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {C₀ D₀ : AlgebraicSpaces B S hS}

/-- Reading a section of an étale restriction back as a section of the inverse image commutes with
restriction along a morphism of charts. -/
theorem etaleSectInv_restrict (g : D₀ ⟶ C₀) (hg : IsEtale B S hS g.hom)
    (M : Modules.{u, u} B S hS C₀.1 C₀.2) {U U' : SmallEtale B S hS D₀.1} (c : U' ⟶ U)
    (s : ((etaleModulePullback.{u, u} B S hS g hg).obj M).val.obj (.op U)) :
    etaleSectInv B S hS g hg M U'
        (M.val.map ((smallEtalePostcomp B S hS g hg).map c).op s) =
      ((modulePullback B S hS g).obj M).val.map c.op (etaleSectInv B S hS g hg M U s) :=
  ((congrArg (fun z ↦ etaleSectInv B S hS g hg M U' (M.val.map
            ((smallEtalePostcomp B S hS g hg).map c).op z))
        (etaleSect_etaleSectInv B S hS g hg M U s)).symm.trans
      (congrArg (etaleSectInv B S hS g hg M U')
        (etaleSect_restrict B S hS g hg M c (etaleSectInv B S hS g hg M U s)).symm)).trans
    (etaleSectInv_etaleSect B S hS g hg M U'
      (((modulePullback B S hS g).obj M).val.map c.op (etaleSectInv B S hS g hg M U s)))

/-- Reading the target of a morphism into an inverse image commutes with restriction along a
morphism of charts. -/
theorem etaleSect_hom_restrict (w : D₀ ⟶ C₀) (hw : IsEtale B S hS w.hom)
    {P : Modules.{u, u} B S hS D₀.1 D₀.2} {N : Modules.{u, u} B S hS C₀.1 C₀.2}
    (ψ : P ⟶ (modulePullback B S hS w).obj N)
    {U U' : SmallEtale B S hS D₀.1} (c : U' ⟶ U) (m : P.val.obj (.op U)) :
    etaleSect B S hS w hw N U' (ψ.val.app (.op U') (P.val.map c.op m)) =
      N.val.map ((smallEtalePostcomp B S hS w hw).map c).op
        (etaleSect B S hS w hw N U (ψ.val.app (.op U) m)) :=
  (congrArg (etaleSect B S hS w hw N U') (val_app_restrict B S hS ψ c m)).trans
    (etaleSect_restrict B S hS w hw N c (ψ.val.app (.op U) m))

variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- The pullback of the transition isomorphism of a descent datum to an algebraic space `T` with a
morphism to `Yᵢ ×_X Yⱼ`. -/
def transitionHom (D : DescentDatum B S hS Yi f) {T : AlgebraicSpaces B S hS} (i j : I)
    (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj) :
    (modulePullback B S hS vi).obj (D.F i) ⟶ (modulePullback B S hS vj).obj (D.F j) :=
  (transitionOn B S hS Yi f D.F D.transition i j v vi vj hi hj).hom

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
