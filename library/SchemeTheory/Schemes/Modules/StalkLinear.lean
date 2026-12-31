/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
import Preliminaries.Categories.MorphismProperty.NatIsoTransport
import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import SchemeTheory.Varieties.EulerChar.CohomologyLinear
public import SchemeTheory.Varieties.StalkStructureMap
import Preliminaries.CohomologyOfSheaves.GlobalDerivedHomLinear

/-!
# The stalk functor of a scheme over a field is linear

For a scheme $X$ over a field $k$ and a point $x$, the functor $M \mapsto M_x$ from
$\mathcal{O}_X$-modules to $\mathcal{O}_{X,x}$-modules and the functor $D(X) \to
D(\mathcal{O}_{X,x})$ which it induces are linear over $k$, where $k$ acts on modules over
$\mathcal{O}_{X,x}$ through $k \to \mathcal{O}_{X,x}$.

## Main results

* `AlgebraicGeometry.Scheme.modulesStalkFunctor_map_smul`: the linearity of the stalk functor.
* `AlgebraicGeometry.Scheme.derivedStalk_map_smul`: the linearity of the induced functor.

## Tags

scheme, stalk, linear functor, derived category
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (x : X)

/-- For a scheme $X$ over a field $k$, a scalar $c \in k$ and a morphism $\varphi$ of
$\mathcal{O}_X$-modules, $(c\varphi)_x$ is the product of $\varphi_x$ with the image of $c$ in
$\mathcal{O}_{X,x}$. -/
theorem modulesStalkFunctor_map_smul (c : k) {M N : X.Modules} (φ : M ⟶ N) :
    letI := modulesLinearOverField k f
    (modulesStalkFunctor X x).map (c • φ) =
      stalkStructureMap k f x c • (modulesStalkFunctor X x).map φ := by
  let := modulesLinearOverField k f
  ext m
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.presheaf m
  have h1 := DCAG.ModuleSkyscraper.modulesStalkFunctor_map_germ x (c • φ) V hV s
  have h2 := DCAG.ModuleSkyscraper.modulesStalkFunctor_map_germ x φ V hV s
  let r : X.ringCatSheaf.obj.obj (op V) :=
    X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (baseFieldToGlobalFunctions k f c)
  have h3 : ((c • φ).val.app (op V)).hom s =
      r • (show N.val.obj (op V) from (φ.val.app (op V)).hom s) :=
    (φ.val.app (op V)).hom.map_smul r s
  have h4 : X.presheaf.germ V x hV r = stalkStructureMap k f x c :=
    X.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤)) x hV (baseFieldToGlobalFunctions k f c)
  refine h1.trans ((congrArg _ h3).trans ?_)
  refine (PresheafOfModules.germ_smul N.val x V hV r _).trans ?_
  exact congrArg₂ (fun (a : X.presheaf.stalk x) (b : (modulesStalkFunctor X x).obj N) ↦ a • b)
    h4 h2.symm

/-- For a scheme $X$ over a field $k$, a scalar $c \in k$ and a morphism $u$ of $D(X)$, the image of
$cu$ in $D(\mathcal{O}_{X,x})$ is the product of the image of $u$ with the image of $c$ in
$\mathcal{O}_{X,x}$. -/
theorem derivedStalk_map_smul (c : k) {E F : DerivedCategory X.Modules} (u : E ⟶ F) :
    letI := modulesLinearOverField k f
    (modulesStalkFunctor X x).mapDerivedCategory.map (c • u) =
      stalkStructureMap k f x c • (modulesStalkFunctor X x).mapDerivedCategory.map u := by
  let := modulesLinearOverField k f
  let : Algebra k (X.presheaf.stalk x) := (stalkStructureMap k f x).toAlgebra
  let : Linear k (ModuleCat.{u} (X.presheaf.stalk x)) := ModuleCat.Algebra.instLinear
  have : (modulesStalkFunctor X x).Linear k :=
    ⟨fun φ c ↦ (modulesStalkFunctor_map_smul k f x c φ).trans (by ext m; rfl)⟩
  rw [Functor.map_smul]
  exact DerivedCategory.smul_eq_smul_of_forall c (stalkStructureMap k f x c)
    (fun B ↦ by ext m; rfl) _

end AlgebraicGeometry.Scheme
