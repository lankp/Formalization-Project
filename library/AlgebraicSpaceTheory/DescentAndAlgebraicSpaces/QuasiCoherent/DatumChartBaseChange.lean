/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/DatumChartBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Canonical
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DatumChartLaws
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DatumChartTransition
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleCanonicalDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.MemberSiteComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PairChartNaturality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local

/-!
# Change of the algebraic space for transition isomorphisms on sections

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm`: the transition isomorphism of
  a descent datum as a morphism between restrictions to étale charts.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionSect_base`: the transition isomorphisms
  on sections are compatible with pullback along étale morphisms.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionEtaleForm_id`: the transition isomorphism
  of a module with itself is the identity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- The transition of a descent datum from a member to itself is the identity. -/
theorem transitionOn_refl (D : DescentDatum B S hS Yi f) {T : AlgebraicSpaces B S hS} (i : I)
    (v : T ⟶ pair B S hS Yi f i i) (w : T ⟶ Yi i)
    (hi : v ≫ pairFst B S hS Yi f i i = w) (hj : v ≫ pairSnd B S hS Yi f i i = w) :
    transitionOn B S hS Yi f D.F D.transition i i v w w hi hj = Iso.refl _ := by
  have h := congrArg Iso.hom (D.cocycle i i i T w w w v v v hi hj hi hj hi hj)
  refine Iso.ext ((Iso.cancel_iso_hom_right _ _
    (transitionOn B S hS Yi f D.F D.transition i i v w w hi hj)).1 ?_)
  exact h.trans (Category.id_comp _).symm

/-- Three morphisms of modules which are the components of three isomorphisms composing to a fourth
agree, on a section, with the component of that fourth. -/
theorem hom_val_app_trans₃_congr {D₀ : AlgebraicSpaces B S hS}
    {P Q R W : Modules.{u, u} B S hS D₀.1 D₀.2} {e₁ : P ≅ Q} {e₂ : Q ≅ R} {e₃ : R ≅ W}
    {E : P ≅ W} (h : e₁ ≪≫ e₂ ≪≫ e₃ = E) (ψ₁ : P ⟶ Q) (ψ₂ : Q ⟶ R) (ψ₃ : R ⟶ W) (ψ : P ⟶ W)
    (hψ₁ : ψ₁ = e₁.hom) (hψ₂ : ψ₂ = e₂.hom) (hψ₃ : ψ₃ = e₃.hom) (hψ : ψ = E.hom)
    (U : SmallEtale B S hS D₀.1) (m : P.val.obj (.op U)) :
    ψ.val.app (.op U) m = ψ₃.val.app (.op U) (ψ₂.val.app (.op U) (ψ₁.val.app (.op U) m)) := by
  subst hψ₁ hψ₂ hψ₃ hψ h
  rfl

/-- The inverse image along `w : T' ⟶ T` of the transition isomorphism on `T`, read through the
comparisons of iterated inverse images, is the transition isomorphism on `T'`. -/
theorem transitionOn_base (D : DescentDatum B S hS Yi f) {T T' : AlgebraicSpaces B S hS}
    (w : T' ⟶ T) (i j : I) (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (hi' : (w ≫ v) ≫ pairFst B S hS Yi f i j = w ≫ vi)
    (hj' : (w ≫ v) ≫ pairSnd B S hS Yi f i j = w ≫ vj) :
    ((modulePullbackCompIso B S hS w vi).app (D.F i)).symm ≪≫
        (modulePullback B S hS w).mapIso
          (transitionOn B S hS Yi f D.F D.transition i j v vi vj hi hj) ≪≫
        (modulePullbackCompIso B S hS w vj).app (D.F j) =
      transitionOn B S hS Yi f D.F D.transition i j (w ≫ v) (w ≫ vi) (w ≫ vj) hi' hj' := by
  rw [transitionOn_comp B S hS Yi f D.F D.transition w i j v vi vj hi hj]
  simp

/-- For `w : T' ⟶ T` étale, the transition isomorphism on `T'` is, on sections over a chart `U` of
`T'`, the transition isomorphism on `T` over the chart of `T` that `U` gives. -/
theorem transitionHom_base_apply (D : DescentDatum B S hS Yi f)
    {T T' : AlgebraicSpaces B S hS} (w : T' ⟶ T) (hw : IsEtale B S hS w.hom) (i j : I)
    (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hvj : IsEtale B S hS vj.hom) (hwvj : IsEtale B S hS (w ≫ vj).hom)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (hi' : (w ≫ v) ≫ pairFst B S hS Yi f i j = w ≫ vi)
    (hj' : (w ≫ v) ≫ pairSnd B S hS Yi f i j = w ≫ vj)
    (U : SmallEtale B S hS T'.1)
    (m : ((modulePullback B S hS (w ≫ vi)).obj (D.F i)).val.obj (.op U)) :
    etaleSect B S hS (w ≫ vj) hwvj (D.F j) U
        ((transitionHom B S hS Yi f D i j (w ≫ v) (w ≫ vi) (w ≫ vj) hi' hj').val.app
          (.op U) m) =
      etaleSect B S hS vj hvj (D.F j) ((smallEtalePostcomp B S hS w hw).obj U)
        ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app
          (.op ((smallEtalePostcomp B S hS w hw).obj U))
          (etaleSect B S hS w hw ((modulePullback B S hS vi).obj (D.F i)) U
            (((modulePullbackCompIso B S hS w vi).inv.app (D.F i)).val.app (.op U) m))) :=
  ((congrArg (etaleSect B S hS (w ≫ vj) hwvj (D.F j) U)
        (hom_val_app_trans₃_congr B S hS
          (transitionOn_base B S hS Yi f D w i j v vi vj hi hj hi' hj')
          ((modulePullbackCompIso B S hS w vi).inv.app (D.F i))
          ((modulePullback B S hS w).map
            (transitionHom B S hS Yi f D i j v vi vj hi hj))
          ((modulePullbackCompIso B S hS w vj).hom.app (D.F j))
          (transitionHom B S hS Yi f D i j (w ≫ v) (w ≫ vi) (w ≫ vj) hi' hj')
          rfl rfl rfl rfl U m)).trans
      ((etaleRestrictionComp B S hS w vj hw hvj hwvj).comp_app (D.F j) U
        (((modulePullback B S hS w).map
            (transitionHom B S hS Yi f D i j v vi vj hi hj)).val.app (.op U)
          (((modulePullbackCompIso B S hS w vi).inv.app (D.F i)).val.app (.op U) m)))).trans
    (congrArg (etaleSect B S hS vj hvj (D.F j) ((smallEtalePostcomp B S hS w hw).obj U))
      (etaleSect_map B S hS w hw (transitionHom B S hS Yi f D i j v vi vj hi hj) U
        (((modulePullbackCompIso B S hS w vi).inv.app (D.F i)).val.app (.op U) m)))

/-- Reading a section of an étale restriction along a composite back as a section of the iterated
inverse image, through the comparison `modulePullbackCompIso` ([Stacks, Tag 03LU]), is reading it
back along the second factor over the induced chart. -/
theorem etaleSect_compIso_inv_etaleSectInv {C₁ T T' : AlgebraicSpaces B S hS} (w : T' ⟶ T)
    (hw : IsEtale B S hS w.hom) (vi : T ⟶ C₁) (hvi : IsEtale B S hS vi.hom)
    (hwvi : IsEtale B S hS (w ≫ vi).hom) (M : Modules.{u, u} B S hS C₁.1 C₁.2)
    (U : SmallEtale B S hS T'.1)
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS vi hvi).obj
      ((smallEtalePostcomp B S hS w hw).obj U)))) :
    etaleSect B S hS w hw ((modulePullback B S hS vi).obj M) U
        (((modulePullbackCompIso B S hS w vi).inv.app M).val.app (.op U)
          (etaleSectInv B S hS (w ≫ vi) hwvi M U s)) =
      etaleSectInv B S hS vi hvi M ((smallEtalePostcomp B S hS w hw).obj U) s :=
  (etaleSectInv_etaleSect B S hS vi hvi M ((smallEtalePostcomp B S hS w hw).obj U)
        (etaleSect B S hS w hw ((modulePullback B S hS vi).obj M) U
          (((modulePullbackCompIso B S hS w vi).inv.app M).val.app (.op U)
            (etaleSectInv B S hS (w ≫ vi) hwvi M U s)))).symm.trans
    ((congrArg (etaleSectInv B S hS vi hvi M ((smallEtalePostcomp B S hS w hw).obj U))
        (((etaleSect_comp_inv B S hS w vi hw hvi hwvi M U
                (etaleSectInv B S hS (w ≫ vi) hwvi M U s)).trans
              (etaleSect_etaleSectInv B S hS (w ≫ vi) hwvi M U s)).trans
          (etaleSect_etaleSectInv B S hS vi hvi M
            ((smallEtalePostcomp B S hS w hw).obj U) s).symm)).trans
      (etaleSectInv_etaleSect B S hS vi hvi M ((smallEtalePostcomp B S hS w hw).obj U)
        (etaleSectInv B S hS vi hvi M ((smallEtalePostcomp B S hS w hw).obj U) s)))

/-- The transition of a descent datum, read on sections over a chart, is natural in the test space.
-/
theorem transitionSect_base (D : DescentDatum B S hS Yi f) {T T' : AlgebraicSpaces B S hS}
    (w : T' ⟶ T) (hw : IsEtale B S hS w.hom) (i j : I) (v : T ⟶ pair B S hS Yi f i j)
    (vi : T ⟶ Yi i) (vj : T ⟶ Yi j) (hvi : IsEtale B S hS vi.hom)
    (hvj : IsEtale B S hS vj.hom) (hwvi : IsEtale B S hS (w ≫ vi).hom)
    (hwvj : IsEtale B S hS (w ≫ vj).hom)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    (hi' : (w ≫ v) ≫ pairFst B S hS Yi f i j = w ≫ vi)
    (hj' : (w ≫ v) ≫ pairSnd B S hS Yi f i j = w ≫ vj)
    (U : SmallEtale B S hS T'.1)
    (s : (D.F i).val.obj (.op ((smallEtalePostcomp B S hS vi hvi).obj
      ((smallEtalePostcomp B S hS w hw).obj U)))) :
    etaleSect B S hS (w ≫ vj) hwvj (D.F j) U
        ((transitionHom B S hS Yi f D i j (w ≫ v) (w ≫ vi) (w ≫ vj) hi' hj').val.app (.op U)
          (etaleSectInv B S hS (w ≫ vi) hwvi (D.F i) U s)) =
      etaleSect B S hS vj hvj (D.F j) ((smallEtalePostcomp B S hS w hw).obj U)
        ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app
          (.op ((smallEtalePostcomp B S hS w hw).obj U))
          (etaleSectInv B S hS vi hvi (D.F i)
            ((smallEtalePostcomp B S hS w hw).obj U) s)) :=
  (transitionHom_base_apply B S hS Yi f D w hw i j v vi vj hvj hwvj hi hj hi' hj' U
        (etaleSectInv B S hS (w ≫ vi) hwvi (D.F i) U s)).trans
    (congrArg (fun z ↦ etaleSect B S hS vj hvj (D.F j)
          ((smallEtalePostcomp B S hS w hw).obj U)
        ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app
          (.op ((smallEtalePostcomp B S hS w hw).obj U)) z))
      (etaleSect_compIso_inv_etaleSectInv B S hS w hw vi hvi hwvi (D.F i) U s))

/-- The transition isomorphism of a descent datum on `T` as a morphism between the restrictions of
the two modules to the étale charts of `T`. -/
def transitionEtaleForm (D : DescentDatum B S hS Yi f) {T : AlgebraicSpaces B S hS} (i j : I)
    (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj) :
    (etaleModulePullback.{u, u} B S hS vi hvi).obj (D.F i) ⟶
      (etaleModulePullback.{u, u} B S hS vj hvj).obj (D.F j) :=
  (modulePullbackIsoEtaleModulePullback B S hS vi hvi).inv.app (D.F i) ≫
    transitionHom B S hS Yi f D i j v vi vj hi hj ≫
    (modulePullbackIsoEtaleModulePullback B S hS vj hvj).hom.app (D.F j)

/-- A morphism that comes from the identity isomorphism is the identity. -/
private theorem hom_eq_id_of_refl {D₀ : AlgebraicSpaces B S hS}
    {P : Modules.{u, u} B S hS D₀.1 D₀.2} {e : P ≅ P} (h : e = Iso.refl P) (ψ : P ⟶ P)
    (hψ : ψ = e.hom) : ψ = 𝟙 P :=
  hψ.trans (congrArg Iso.hom h)

/-- The conjugate of an identity by an isomorphism is the identity. -/
private theorem inv_comp_comp_hom_eq_id {D₀ : AlgebraicSpaces B S hS}
    {P Q : Modules.{u, u} B S hS D₀.1 D₀.2} (e : P ≅ Q) (ψ : P ⟶ P) (hψ : ψ = 𝟙 P)
    (θ : Q ⟶ Q) (hθ : θ = e.inv ≫ ψ ≫ e.hom) : θ = 𝟙 Q := by
  subst hψ hθ
  simp

/-- The transition isomorphism of a module of a descent datum with itself is the identity. -/
theorem transitionEtaleForm_id (D : DescentDatum B S hS Yi f) {T : AlgebraicSpaces B S hS}
    (i : I) (v : T ⟶ pair B S hS Yi f i i) (w : T ⟶ Yi i) (hw : IsEtale B S hS w.hom)
    (hi : v ≫ pairFst B S hS Yi f i i = w) (hj : v ≫ pairSnd B S hS Yi f i i = w) :
    transitionEtaleForm B S hS Yi f D i i v w w hw hw hi hj =
      𝟙 ((etaleModulePullback.{u, u} B S hS w hw).obj (D.F i)) :=
  inv_comp_comp_hom_eq_id B S hS
    ((modulePullbackIsoEtaleModulePullback B S hS w hw).app (D.F i))
    (transitionHom B S hS Yi f D i i v w w hi hj)
    (hom_eq_id_of_refl B S hS (transitionOn_refl B S hS Yi f D i v w hi hj)
      (transitionHom B S hS Yi f D i i v w w hi hj) rfl)
    (transitionEtaleForm B S hS Yi f D i i v w w hw hw hi hj) rfl

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
