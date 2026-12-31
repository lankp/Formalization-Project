/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/PullbackCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import SchemeTheory.LimitsOfSchemes.CanonicalAffine

/-!
# The canonical isomorphism of an iterated pullback

For `q ≫ g = pi` and a sheaf of modules `F`, properties of the canonical isomorphism
`q^*(g^*F) ⟶ pi^*F`.

## Main definitions

* `DCAG.AlgebraicGeometry.ModuleLimits.canIso`: the canonical isomorphism.
* `DCAG.AlgebraicGeometry.ModuleLimits.canNatIso`: the same as an isomorphism of functors.
* `DCAG.AlgebraicGeometry.ModuleLimits.canStep`: the pullback along `m` of a morphism between
  pullbacks along `g`, as a morphism between pullbacks along `m ≫ g`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.canHom_comp`: the cocycle condition.
* `DCAG.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff`: a morphism is an isomorphism
  after pullback along `pi` if and only if it is so after pullback along `g` and then along `q`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.Modules

universe u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### The canonical comparison as an isomorphism -/

section Iso

variable {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X) (hpi : q ≫ g = pi)
  (F : X.Modules)

/-- The canonical isomorphism of an iterated pullback with the pullback of the composite. -/
noncomputable def canIso :
    (Scheme.Modules.pullback q).obj ((Scheme.Modules.pullback g).obj F) ≅
      (Scheme.Modules.pullback pi).obj F :=
  (Scheme.Modules.pullbackComp q g).app F ≪≫ (Scheme.Modules.pullbackCongr hpi).app F

/-- The underlying morphism of `canIso` is `canHom`. -/
@[simp] theorem canIso_hom : (canIso q g pi hpi F).hom = canHom q g pi hpi F := rfl

/-- For the composite `q ≫ g` itself, `canHom` is given by
`AlgebraicGeometry.Scheme.Modules.pullbackComp`. -/
theorem canHom_rfl : canHom q g (q ≫ g) rfl F = (Scheme.Modules.pullbackComp q g).hom.app F := by
  simp [canHom, Scheme.Modules.pullbackCongr]

end Iso

/-! ### The cocycle condition -/

/-- For three morphisms `V ⟶ W ⟶ Z ⟶ X`, the two canonical morphisms from the threefold iterated
pullback of `F` to the pullback along the composite agree. -/
@[reassoc]
theorem canHom_comp {V W Z X : Scheme.{u}} (r : V ⟶ W) (q : W ⟶ Z) (g : Z ⟶ X) (s : V ⟶ Z)
    (pi : W ⟶ X) (t : V ⟶ X) (hs : r ≫ q = s) (hpi : q ≫ g = pi) (ht : s ≫ g = t)
    (hrt : r ≫ pi = t) (F : X.Modules) :
    (Scheme.Modules.pullback r).map (canHom q g pi hpi F) ≫ canHom r pi t hrt F
      = canHom r q s hs ((Scheme.Modules.pullback g).obj F) ≫ canHom s g t ht F := by
  subst hpi
  subst hs
  subst ht
  have key := CategoryTheory.NatTrans.congr_app
    (Scheme.Modules.pseudofunctor_associativity (f := r) (g := q) (h := g)) F
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, eqToHom_app, Category.id_comp] at key
  have hE : (Scheme.Modules.pullback (r ≫ q ≫ g)).obj F
      = (Scheme.Modules.pullback ((r ≫ q) ≫ g)).obj F := by rw [hrt]
  have e1 : canHom r (q ≫ g) ((r ≫ q) ≫ g) hrt F
      = (Scheme.Modules.pullbackComp r (q ≫ g)).hom.app F ≫ eqToHom hE := by
    simp [canHom, Scheme.Modules.pullbackCongr]
  rw [canHom_rfl, canHom_rfl, canHom_rfl, e1, ← key]
  simp

/-! ### Transporting along a further morphism -/

/-- The pullback along `m` of a morphism between pullbacks along `g`, as a morphism between
pullbacks along `mg = m ≫ g`. -/
noncomputable def canStep {Zk Zj Zi : Scheme.{u}} (m : Zk ⟶ Zj) (g : Zj ⟶ Zi) (mg : Zk ⟶ Zi)
    (hmg : m ≫ g = mg) {F G : Zi.Modules}
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G) :
    (Scheme.Modules.pullback mg).obj F ⟶ (Scheme.Modules.pullback mg).obj G :=
  (canIso m g mg hmg F).inv ≫ (Scheme.Modules.pullback m).map ψ ≫ (canIso m g mg hmg G).hom

/-- If a morphism `ψ` between pullbacks along `g` pulls back to a morphism `φ` between pullbacks
along `πi`, so does its pullback along `m`. -/
theorem canonical_eq_of_further_step {L Zk Zj Zi : Scheme.{u}} (πk : L ⟶ Zk) (m : Zk ⟶ Zj)
    (πj : L ⟶ Zj) (hm : πk ≫ m = πj) (g : Zj ⟶ Zi) (πi : L ⟶ Zi) (hg : πj ≫ g = πi)
    (mg : Zk ⟶ Zi) (hmg : m ≫ g = mg) (hki : πk ≫ mg = πi) {F G : Zi.Modules}
    (ψ : (Scheme.Modules.pullback g).obj F ⟶ (Scheme.Modules.pullback g).obj G)
    (φ : (Scheme.Modules.pullback πi).obj F ⟶ (Scheme.Modules.pullback πi).obj G)
    (h : (Scheme.Modules.pullback πj).map ψ ≫ canHom πj g πi hg G
      = canHom πj g πi hg F ≫ φ) :
    (Scheme.Modules.pullback πk).map (canStep m g mg hmg ψ) ≫ canHom πk mg πi hki G
      = canHom πk mg πi hki F ≫ φ := by
  have coc := canHom_comp πk m g πj mg πi hm hmg hg hki
  simp only [canStep, Functor.map_comp, Category.assoc, canIso_hom]
  rw [coc, canHom_naturality_assoc, h, ← reassoc_of% (coc F), ← canIso_hom m g mg hmg F,
    Iso.inv_hom_id_map_assoc]

/-- The iterated pullback along `q` and `g` is naturally isomorphic to the pullback along the
composite. -/
noncomputable def canNatIso {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X)
    (hpi : q ≫ g = pi) :
    Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback q ≅ Scheme.Modules.pullback pi :=
  Scheme.Modules.pullbackComp q g ≪≫ Scheme.Modules.pullbackCongr hpi

/-- The iterated pullback of a morphism of modules is an isomorphism if and only if its pullback
along the composite is. -/
theorem isIso_pullback_map_comp_iff {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X)
    (hpi : q ≫ g = pi) {F F' : X.Modules} (χ : F ⟶ F') :
    IsIso ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback g).map χ)) ↔
      IsIso ((Scheme.Modules.pullback pi).map χ) := by
  rw [← isIso_comp_left_iff (canHom q g pi hpi F) ((Scheme.Modules.pullback pi).map χ),
    ← canHom_naturality, isIso_comp_right_iff]

end DCAG.AlgebraicGeometry.ModuleLimits
