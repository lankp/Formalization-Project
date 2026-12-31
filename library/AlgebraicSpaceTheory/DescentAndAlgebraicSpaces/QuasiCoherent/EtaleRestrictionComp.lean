/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/EtaleComparisonRepresentable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompJoin
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting

/-!
# Iterated pullbacks along étale morphisms on sections

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleRestrictionComp`: the comparison of iterated
  pullbacks along étale morphisms commutes with the identification of sections over étale charts.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.etaleSect_comparisonComposite`: on sections, the
  canonical comparison of two iterated pullbacks along étale morphisms is the equality of the two
  charts.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {A C D P Q R : AlgebraicSpaces B S hS}

/-- The comparison of pullbacks along a composable pair of étale morphisms is compatible with
restriction to étale charts. -/
theorem etaleRestrictionComp (h : D ⟶ A) (g : A ⟶ C) (hh : IsEtale B S hS h.hom)
    (hg : IsEtale B S hS g.hom) (hhg : IsEtale B S hS (h ≫ g).hom) :
    EtaleRestrictionComp B S hS h g hh hg hhg :=
  ⟨(modulePullbackCompIsoEtaleRestriction B S hS).comp_app h g hh hg hhg⟩

/-- The same compatibility, read in the inverse direction of the comparison of [Stacks, Tag 03LU].
-/
theorem etaleSect_comp_inv (h : D ⟶ A)
    (g : A ⟶ C) (hh : IsEtale B S hS h.hom) (hg : IsEtale B S hS g.hom)
    (hhg : IsEtale B S hS (h ≫ g).hom)
    (M : Modules.{u, u} B S hS C.1 C.2)
    (U : SmallEtale B S hS D.1)
    (m : ((modulePullback B S hS (h ≫ g)).obj M).val.obj (.op U)) :
    etaleSect B S hS g hg M ((smallEtalePostcomp B S hS h hh).obj U)
        (etaleSect B S hS h hh ((modulePullback B S hS g).obj M) U
          (((modulePullbackCompIso B S hS h g).inv.app M).val.app (.op U) m)) =
      etaleSect B S hS (h ≫ g) hhg M U m := by
  refine ((etaleRestrictionComp B S hS h g hh hg hhg).comp_app M U
    (((modulePullbackCompIso B S hS h g).inv.app M).val.app (.op U) m)).symm.trans ?_
  refine congrArg (etaleSect B S hS (h ≫ g) hhg M U) ?_
  have h1 : ((modulePullbackCompIso B S hS h g).inv.app M).val.app (.op U) ≫
      ((modulePullbackCompIso B S hS h g).hom.app M).val.app (.op U) = 𝟙 _ :=
    congrArg (fun φ ↦ φ.val.app (.op U)) ((modulePullbackCompIso B S hS h g).inv_hom_id_app M)
  exact CategoryTheory.congr_fun h1 m

/-- Reading a section through a composite of three isomorphisms of modules is reading it through
the three in turn. -/
theorem trans_hom_val_app {X Y Z W : Modules.{u, u} B S hS A.1 A.2} (α : X ≅ Y) (β : Y ≅ Z)
    (γ : Z ≅ W) (U : SmallEtale B S hS A.1) (m : X.val.obj (.op U)) :
    ((α ≪≫ β ≪≫ γ).hom).val.app (.op U) m =
      γ.hom.val.app (.op U) (β.hom.val.app (.op U) (α.hom.val.app (.op U) m)) :=
  rfl

/-- The canonical comparison ([Stacks, Tag 04W5]), as a composite of comparisons of iterated
inverse images, is on sections over a chart the transport along the equality of the two composite
charts. -/
theorem etaleSect_comparisonComposite
    (a : P ⟶ Q) (b : P ⟶ R)
    (fi : Q ⟶ A) (fj : R ⟶ A) (h : a ≫ fi = b ≫ fj) (ha : IsEtale B S hS a.hom)
    (hb : IsEtale B S hS b.hom) (hfi : IsEtale B S hS fi.hom) (hfj : IsEtale B S hS fj.hom)
    (hafi : IsEtale B S hS (a ≫ fi).hom) (hbfj : IsEtale B S hS (b ≫ fj).hom)
    (M : Modules.{u, u} B S hS A.1 A.2) (U : SmallEtale B S hS P.1)
    (m : ((modulePullback B S hS a).obj ((modulePullback B S hS fi).obj M)).val.obj (.op U)) :
    etaleSect B S hS fj hfj M ((smallEtalePostcomp B S hS b hb).obj U)
        (etaleSect B S hS b hb ((modulePullback B S hS fj).obj M) U
          (((modulePullbackCompIso B S hS b fj).inv.app M).val.app (.op U)
            ((eqToHom (congrArg (fun q : P ⟶ A ↦ (modulePullback B S hS q).obj M) h)).val.app
              (.op U) (((modulePullbackCompIso B S hS a fi).hom.app M).val.app (.op U) m)))) =
      eqToHom (congrArg (fun V : SmallEtale B S hS A.1 ↦ M.val.presheaf.obj (.op V))
          (smallEtalePostcomp_obj_congr B S hS hafi hbfj h U))
        (etaleSect B S hS fi hfi M ((smallEtalePostcomp B S hS a ha).obj U)
          (etaleSect B S hS a ha ((modulePullback B S hS fi).obj M) U m)) := by
  rw [etaleSect_comp_inv B S hS b fj hb hfj hbfj M U,
    etaleSect_eqToHom B S hS hafi hbfj h M U,
    (etaleRestrictionComp B S hS a fi ha hfi hafi).comp_app M U m]

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
