/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ToposModuleBaseChangeSpellings.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeSquare
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ToposModuleBaseChangeHorizontal
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangePasting
import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport

/-!
# The base change map for the direct images of ringed topoi and of modules

For a commutative square of algebraic spaces, the map `g^*f_* ⟶ f'_*(g')^*` formed with the direct
images of ringed topoi is the one formed with the direct images of modules. -/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.Cohomology.BaseChange

section MateSpelling

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- The mate of a natural transformation, under isomorphisms of the right adjoints and of the two
functors between them. -/
theorem mate_ofNatIsoRight {G : B ⥤ D} {P Q : D ⥤ B} (adj : G ⊣ P) (i : P ≅ Q)
    {G' : A ⥤ C} {P' Q' : C ⥤ A} (adj' : G' ⊣ P') (i' : P' ≅ Q')
    {F H : A ⥤ B} (j : F ≅ H) {F' H' : C ⥤ D} (j' : F' ≅ H')
    (e : Q' ⋙ H ≅ H' ⋙ Q) :
    mate adj adj' F F'
        ((Functor.isoWhiskerLeft P' j ≪≫ Functor.isoWhiskerRight i' H) ≪≫ e ≪≫
          (Functor.isoWhiskerLeft F' i ≪≫ Functor.isoWhiskerRight j' Q).symm) =
      Functor.whiskerRight j.hom G ≫
        mate (adj.ofNatIsoRight i) (adj'.ofNatIsoRight i') H H' e ≫
        Functor.whiskerLeft G' j'.inv := by
  ext X
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app, mate_app,
    Iso.trans_hom, Iso.symm_hom, Iso.trans_inv, Functor.isoWhiskerLeft_hom,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_hom, Functor.isoWhiskerRight_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Adjunction.ofNatIsoRight_unit,
    Adjunction.ofNatIsoRight_counit, Functor.map_comp, Category.assoc]
  have h1 : G.map (F.map (adj'.unit.app X)) ≫ G.map (j.hom.app (P'.obj (G'.obj X))) =
      G.map (j.hom.app X) ≫ G.map (H.map (adj'.unit.app X)) := by
    rw [← G.map_comp, ← G.map_comp]
    exact congrArg G.map (j.hom.naturality (adj'.unit.app X))
  have h2 : G.map (Q.map (j'.inv.app (G'.obj X))) ≫
        G.map (i.inv.app (F'.obj (G'.obj X))) ≫ adj.counit.app (F'.obj (G'.obj X)) =
      G.map (i.inv.app (H'.obj (G'.obj X))) ≫
        adj.counit.app (H'.obj (G'.obj X)) ≫ j'.inv.app (G'.obj X) := by
    rw [← Category.assoc, ← G.map_comp, i.inv.naturality (j'.inv.app (G'.obj X)), G.map_comp,
      Category.assoc, adj.counit_naturality (j'.inv.app (G'.obj X))]
  rw [reassoc_of% h1, h2]

end MateSpelling

end DCAG.Cohomology.BaseChange

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y X' Y' : AlgebraicSpaces B S hS}

section Square

variable (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- The two maps `g^*f_* ⟶ f'_*(g')^*` agree under the isomorphisms `modulePushforwardIso` at `f`
and `f'`. -/
theorem toposModuleBaseChangeMap_eq_moduleBaseChangeMap (comm : g' ≫ f = f' ≫ g) :
    toposModuleBaseChangeMap f g f' g' comm =
      Functor.whiskerRight (modulePushforwardIso B S hS f).hom (modulePullback B S hS g) ≫
        moduleBaseChangeMap f g f' g' comm ≫
        Functor.whiskerLeft (modulePullback B S hS g') (modulePushforwardIso B S hS f').inv := by
  rw [moduleBaseChangeMap_eq_mate f g f' g' comm]
  exact DCAG.Cohomology.BaseChange.mate_ofNatIsoRight
    (toposModulePullbackAdjunction g) (modulePushforwardIso B S hS g)
    (toposModulePullbackAdjunction g') (modulePushforwardIso B S hS g')
    (modulePushforwardIso B S hS f) (modulePushforwardIso B S hS f')
    (modulePushforwardSquareComparisonIso f g f' g' comm)

/-- The two maps `g^*f_*K ⟶ f'_*(g')^*K` agree under the isomorphisms `modulePushforwardIso` at `f`
and `f'`. -/
theorem toposModuleBaseChangeMap_app_eq (comm : g' ≫ f = f' ≫ g)
    (K : Modules.{u, u} B S hS X.1 X.2) :
    (toposModuleBaseChangeMap f g f' g' comm).app K =
      (modulePullback B S hS g).map ((modulePushforwardIso B S hS f).hom.app K) ≫
        (moduleBaseChangeMap f g f' g' comm).app K ≫
        (modulePushforwardIso B S hS f').inv.app ((modulePullback B S hS g').obj K) :=
  congrArg (fun φ ↦ φ.app K) (toposModuleBaseChangeMap_eq_moduleBaseChangeMap f g f' g' comm)

end Square

end AlgebraicGeometry.Space
