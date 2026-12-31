/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/DatumChartLaws.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.DatumChartTransition

/-!
# The cocycle condition on sections over étale charts

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionSect_restrict`: the transition
  isomorphisms of a descent datum commute with restriction.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.transitionSect_comp`: they satisfy the cocycle
  condition on sections.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type v} {X : AlgebraicSpaces B S hS} (Yi : I → AlgebraicSpaces B S hS)
  (f : ∀ i, Yi i ⟶ X)

/-- The transition of a descent datum, read on sections over a chart, is natural in the chart. -/
theorem transitionSect_restrict (D : DescentDatum B S hS Yi f) {T : AlgebraicSpaces B S hS}
    (i j : I) (v : T ⟶ pair B S hS Yi f i j) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j)
    (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom)
    (hi : v ≫ pairFst B S hS Yi f i j = vi) (hj : v ≫ pairSnd B S hS Yi f i j = vj)
    {U U' : SmallEtale B S hS T.1} (c : U' ⟶ U)
    (s : (D.F i).val.obj (.op ((smallEtalePostcomp B S hS vi hvi).obj U))) :
    etaleSect B S hS vj hvj (D.F j) U'
        ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app (.op U')
          (etaleSectInv B S hS vi hvi (D.F i) U'
            ((D.F i).val.map ((smallEtalePostcomp B S hS vi hvi).map c).op s))) =
      (D.F j).val.map ((smallEtalePostcomp B S hS vj hvj).map c).op
        (etaleSect B S hS vj hvj (D.F j) U
          ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app (.op U)
            (etaleSectInv B S hS vi hvi (D.F i) U s))) :=
  (congrArg (fun z ↦ etaleSect B S hS vj hvj (D.F j) U'
        ((transitionHom B S hS Yi f D i j v vi vj hi hj).val.app (.op U') z))
      (etaleSectInv_restrict B S hS vi hvi (D.F i) c s)).trans
    (etaleSect_hom_restrict B S hS vj hvj (transitionHom B S hS Yi f D i j v vi vj hi hj) c
      (etaleSectInv B S hS vi hvi (D.F i) U s))

/-- Two morphisms of modules which are the components of two isomorphisms whose composite is a
third agree, on a section, with the component of that third. -/
theorem hom_val_app_comp_congr {D₀ : AlgebraicSpaces B S hS}
    {P Q R : Modules.{u, u} B S hS D₀.1 D₀.2} {e : P ≅ Q} {e' : Q ≅ R} {e'' : P ≅ R}
    (h : e ≪≫ e' = e'') (ψ : P ⟶ Q) (ψ' : Q ⟶ R) (ψ'' : P ⟶ R)
    (hψ : ψ = e.hom) (hψ' : ψ' = e'.hom) (hψ'' : ψ'' = e''.hom)
    (U : SmallEtale B S hS D₀.1) (m : P.val.obj (.op U)) :
    ψ'.val.app (.op U) (ψ.val.app (.op U) m) = ψ''.val.app (.op U) m := by
  subst hψ hψ' hψ'' h
  rfl

/-- The cocycle condition of a descent datum, read on sections over a chart of a test space. For
three members of the family and a test space mapping compatibly to all three, the transitions from
`i` to `j` and from `j` to `k` compose, on sections of the inverse images over a chart, to the
transition from `i` to `k`. -/
theorem transitionHom_comp_apply (D : DescentDatum B S hS Yi f) (i j k : I)
    (T : AlgebraicSpaces B S hS) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j) (vk : T ⟶ Yi k)
    (vij : T ⟶ pair B S hS Yi f i j) (vjk : T ⟶ pair B S hS Yi f j k)
    (vik : T ⟶ pair B S hS Yi f i k)
    (hij₀ : vij ≫ pairFst B S hS Yi f i j = vi) (hij₁ : vij ≫ pairSnd B S hS Yi f i j = vj)
    (hjk₀ : vjk ≫ pairFst B S hS Yi f j k = vj) (hjk₁ : vjk ≫ pairSnd B S hS Yi f j k = vk)
    (hik₀ : vik ≫ pairFst B S hS Yi f i k = vi) (hik₁ : vik ≫ pairSnd B S hS Yi f i k = vk)
    (U : SmallEtale B S hS T.1)
    (m : ((modulePullback B S hS vi).obj (D.F i)).val.obj (.op U)) :
    (transitionHom B S hS Yi f D j k vjk vj vk hjk₀ hjk₁).val.app (.op U)
        ((transitionHom B S hS Yi f D i j vij vi vj hij₀ hij₁).val.app (.op U) m) =
      (transitionHom B S hS Yi f D i k vik vi vk hik₀ hik₁).val.app (.op U) m :=
  hom_val_app_comp_congr B S hS
    (e := transitionOn B S hS Yi f D.F D.transition i j vij vi vj hij₀ hij₁)
    (e' := transitionOn B S hS Yi f D.F D.transition j k vjk vj vk hjk₀ hjk₁)
    (e'' := transitionOn B S hS Yi f D.F D.transition i k vik vi vk hik₀ hik₁)
    (D.cocycle i j k T vi vj vk vij vjk vik hij₀ hij₁ hjk₀ hjk₁ hik₀ hik₁)
    (transitionHom B S hS Yi f D i j vij vi vj hij₀ hij₁)
    (transitionHom B S hS Yi f D j k vjk vj vk hjk₀ hjk₁)
    (transitionHom B S hS Yi f D i k vik vi vk hik₀ hik₁) rfl rfl rfl U m

/-- The transition of a descent datum, read on sections over a chart, composes across three
members. -/
theorem transitionSect_comp (D : DescentDatum B S hS Yi f) (i j k : I)
    (T : AlgebraicSpaces B S hS) (vi : T ⟶ Yi i) (vj : T ⟶ Yi j) (vk : T ⟶ Yi k)
    (hvi : IsEtale B S hS vi.hom) (hvj : IsEtale B S hS vj.hom) (hvk : IsEtale B S hS vk.hom)
    (vij : T ⟶ pair B S hS Yi f i j) (vjk : T ⟶ pair B S hS Yi f j k)
    (vik : T ⟶ pair B S hS Yi f i k)
    (hij₀ : vij ≫ pairFst B S hS Yi f i j = vi) (hij₁ : vij ≫ pairSnd B S hS Yi f i j = vj)
    (hjk₀ : vjk ≫ pairFst B S hS Yi f j k = vj) (hjk₁ : vjk ≫ pairSnd B S hS Yi f j k = vk)
    (hik₀ : vik ≫ pairFst B S hS Yi f i k = vi) (hik₁ : vik ≫ pairSnd B S hS Yi f i k = vk)
    (U : SmallEtale B S hS T.1)
    (s : (D.F i).val.obj (.op ((smallEtalePostcomp B S hS vi hvi).obj U))) :
    etaleSect B S hS vk hvk (D.F k) U
        ((transitionHom B S hS Yi f D j k vjk vj vk hjk₀ hjk₁).val.app (.op U)
          (etaleSectInv B S hS vj hvj (D.F j) U
            (etaleSect B S hS vj hvj (D.F j) U
              ((transitionHom B S hS Yi f D i j vij vi vj hij₀ hij₁).val.app (.op U)
                (etaleSectInv B S hS vi hvi (D.F i) U s))))) =
      etaleSect B S hS vk hvk (D.F k) U
        ((transitionHom B S hS Yi f D i k vik vi vk hik₀ hik₁).val.app (.op U)
          (etaleSectInv B S hS vi hvi (D.F i) U s)) :=
  (congrArg (fun z ↦ etaleSect B S hS vk hvk (D.F k) U
        ((transitionHom B S hS Yi f D j k vjk vj vk hjk₀ hjk₁).val.app (.op U) z))
      (etaleSectInv_etaleSect B S hS vj hvj (D.F j) U
        ((transitionHom B S hS Yi f D i j vij vi vj hij₀ hij₁).val.app (.op U)
          (etaleSectInv B S hS vi hvi (D.F i) U s)))).trans
    (congrArg (etaleSect B S hS vk hvk (D.F k) U)
      (transitionHom_comp_apply B S hS Yi f D i j k T vi vj vk vij vjk vik
        hij₀ hij₁ hjk₀ hjk₁ hik₀ hik₁ U (etaleSectInv B S hS vi hvi (D.F i) U s)))

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
