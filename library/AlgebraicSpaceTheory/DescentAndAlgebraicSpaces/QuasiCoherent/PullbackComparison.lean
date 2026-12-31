/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/FpqcChartFullness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.Pullback

/-!
# The comparison of iterated pullbacks of modules

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_trans`: the comparisons for a
  factorization into three morphisms agree.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.pullbackComparison_naturality`: the comparison is
  natural in the module.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {A P P' Q : AlgebraicSpaces B S hS}

/-- Let `t = m ≫ p ≫ k`. The comparison of the pullback along `t` with that along `k`, then `p`,
then `m` does not depend on the order in which the compositions `p ≫ k` and `m ≫ p` are taken. -/
theorem pullbackComparison_trans (m : P' ⟶ P) (p : P ⟶ Q) (k : Q ⟶ A) (r : P ⟶ A)
    (hr : p ≫ k = r) (s : P' ⟶ Q) (hs : m ≫ p = s) (t : P' ⟶ A) (ht : m ≫ r = t)
    (hst : s ≫ k = t) (M' : Modules.{u, u} B S hS A.1 A.2) :
    pullbackComparison B S hS m r t ht M' ≪≫
        (modulePullback B S hS m).mapIso (pullbackComparison B S hS p k r hr M') =
      pullbackComparison B S hS s k t hst M' ≪≫
        pullbackComparison B S hS m p s hs ((modulePullback B S hS k).obj M') := by
  subst hr
  subst hs
  subst ht
  rw [pullbackComparison_rfl, pullbackComparison_rfl, pullbackComparison_rfl,
    pullbackComparison]
  refine Iso.ext ?_
  simp only [Iso.trans_hom, Iso.symm_hom, Iso.app_inv, eqToIso.inv, eqToHom_refl,
    Category.id_comp]
  exact modulePullbackCompIso_inv_app_assoc B S hS m p k M'

/-- The morphisms of `pullbackComparison_trans`. -/
theorem pullbackComparison_trans_hom (m : P' ⟶ P) (p : P ⟶ Q) (k : Q ⟶ A) (r : P ⟶ A)
    (hr : p ≫ k = r) (s : P' ⟶ Q) (hs : m ≫ p = s) (t : P' ⟶ A) (ht : m ≫ r = t)
    (hst : s ≫ k = t) (M' : Modules.{u, u} B S hS A.1 A.2) :
    (pullbackComparison B S hS m r t ht M').hom ≫
        (modulePullback B S hS m).map (pullbackComparison B S hS p k r hr M').hom =
      (pullbackComparison B S hS s k t hst M').hom ≫
        (pullbackComparison B S hS m p s hs ((modulePullback B S hS k).obj M')).hom := by
  simpa only [Iso.trans_hom, Functor.mapIso_hom] using
    congrArg Iso.hom (pullbackComparison_trans B S hS m p k r hr s hs t ht hst M')

/-- The inverses of the morphisms of `pullbackComparison_trans`. -/
theorem pullbackComparison_trans_inv (m : P' ⟶ P) (p : P ⟶ Q) (k : Q ⟶ A) (r : P ⟶ A)
    (hr : p ≫ k = r) (s : P' ⟶ Q) (hs : m ≫ p = s) (t : P' ⟶ A) (ht : m ≫ r = t)
    (hst : s ≫ k = t) (M' : Modules.{u, u} B S hS A.1 A.2) :
    (modulePullback B S hS m).map (pullbackComparison B S hS p k r hr M').inv ≫
        (pullbackComparison B S hS m r t ht M').inv =
      (pullbackComparison B S hS m p s hs ((modulePullback B S hS k).obj M')).inv ≫
        (pullbackComparison B S hS s k t hst M').inv := by
  simpa only [Iso.trans_inv, Functor.mapIso_inv] using
    congrArg Iso.inv (pullbackComparison_trans B S hS m p k r hr s hs t ht hst M')

/-- The comparison of the pullback along a composition with the iterated pullback is natural in the
module. -/
theorem pullbackComparison_naturality {A P T : AlgebraicSpaces B S hS} (w : T ⟶ P) (p : P ⟶ A)
    (x : T ⟶ A) (hx : w ≫ p = x) {M N : Modules.{u, u} B S hS A.1 A.2} (a : M ⟶ N) :
    (modulePullback B S hS x).map a ≫ (pullbackComparison B S hS w p x hx N).hom =
      (pullbackComparison B S hS w p x hx M).hom ≫
        (modulePullback B S hS w).map ((modulePullback B S hS p).map a) := by
  subst hx
  simp only [pullbackComparison_rfl, Iso.symm_hom, Iso.app_inv]
  exact (modulePullbackCompIso B S hS w p).inv.naturality a

/-- The inverse of the comparison of the pullback along a composition with the iterated pullback is
natural in the module. -/
theorem pullbackComparison_inv_naturality {A P T : AlgebraicSpaces B S hS} (w : T ⟶ P)
    (p : P ⟶ A) (x : T ⟶ A) (hx : w ≫ p = x) {M N : Modules.{u, u} B S hS A.1 A.2} (a : M ⟶ N) :
    (modulePullback B S hS w).map ((modulePullback B S hS p).map a) ≫
        (pullbackComparison B S hS w p x hx N).inv =
      (pullbackComparison B S hS w p x hx M).inv ≫ (modulePullback B S hS x).map a := by
  rw [Iso.comp_inv_eq, Category.assoc, pullbackComparison_naturality B S hS w p x hx a,
    Iso.inv_hom_id_assoc]

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
