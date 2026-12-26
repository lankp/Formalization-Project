/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.Skyscraper
public import StacksFrontier.AlgebraicGeometry.BaseChange.TorIndependence.DerivedStalk

/-!
# The stalk of the skyscraper sheaf at a closed point

For a closed point $x$ of a scheme $X$ with closed immersion $i_x \colon
\operatorname{Spec}(\kappa(x)) \to X$, the stalk at $x$ of
$(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ is $\kappa(x)$, the germ of the section $1$
corresponding to $1$.

## Main definitions

* `FourierMukai.CompleteIntersection.stalkResidueFieldSheafIso`: the isomorphism of
  $\mathcal{O}_{X,x}$-modules $((i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))})_x \cong
  \kappa(x)$.
* `FourierMukai.CompleteIntersection.derivedStalkSkyscraperObjIso`: the isomorphism
  $(R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))})_x \cong \kappa(x)$ in
  $D(\mathcal{O}_{X,x})$.

## Main results

* `FourierMukai.CompleteIntersection.stalkResidueFieldSheafIso_hom_germ_one`: the first isomorphism
  sends the germ of $1$ to $1$, which determines it.

## References

* [Lan26l], Lemma 3.1
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Stacks.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

noncomputable section

namespace FourierMukai.CompleteIntersection

variable {X : Scheme.{u}} (x : X)

/-- The $\mathcal{O}_X$-module $(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ of a point $x$
of a scheme $X$.  It is an abbreviation so that the lemmas on the direct image apply. -/
abbrev residueFieldSheaf : X.Modules :=
  (Scheme.Modules.pushforward (X.fromSpecResidueField x)).obj
    (SheafOfModules.unit (Spec (X.residueField x)).ringCatSheaf)

/-- The germ at $x$ of the section of $(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ over $V$
defined by a function on $i_x^{-1}(V)$. -/
def residueFieldSheafGerm (V : X.Opens) (hV : x ∈ V)
    (s : Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ V)) :
    (modulesStalkFunctor X x).obj (residueFieldSheaf x) :=
  (residueFieldSheaf x).presheaf.germ V x hV s

/-- The germ of a function $r$ on $V$ multiplies germs of sections of
$(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ through the pullback of $r$ along $i_x$. -/
theorem germ_smul_residueFieldSheafGerm (V : X.Opens) (hV : x ∈ V) (r : Γ(X, V))
    (s : Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ V)) :
    X.presheaf.germ V x hV r • residueFieldSheafGerm x V hV s =
      residueFieldSheafGerm x V hV ((X.fromSpecResidueField x).app V r * s) :=
  (Stacks.ModuleSkyscraper.germ_smul' (residueFieldSheaf x).val x V hV r s).symm

/-- The germ of the section $1$ does not depend on the open neighborhood. -/
theorem residueFieldSheafGerm_one (V : X.Opens) (hV : x ∈ V) :
    residueFieldSheafGerm x V hV 1 = residueFieldSheafGerm x ⊤ trivial 1 := by
  have h := TopCat.Presheaf.germ_res_apply (residueFieldSheaf x).presheaf
    (homOfLE (le_top : V ≤ ⊤)) x hV (1 : Γ(Spec (X.residueField x), ⊤))
  refine Eq.trans ?_ h
  exact congrArg (residueFieldSheafGerm x V hV) (map_one
    ((Spec (X.residueField x)).presheaf.map (homOfLE (Scheme.Hom.preimage_mono
      (X.fromSpecResidueField x) (le_top : V ≤ ⊤))).op).hom).symm

/-- The linear map $\mathcal{O}_{X,x} \to
((i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))})_x$ which sends $1$ to the germ of $1$. -/
def toStalkResidueFieldSheaf : X.presheaf.stalk x →ₗ[X.presheaf.stalk x]
    (modulesStalkFunctor X x).obj (residueFieldSheaf x) :=
  LinearMap.toSpanSingleton _ _ (residueFieldSheafGerm x ⊤ trivial 1)

/-- The map `toStalkResidueFieldSheaf` on germs. -/
theorem toStalkResidueFieldSheaf_germ (V : X.Opens) (hV : x ∈ V) (r : Γ(X, V)) :
    toStalkResidueFieldSheaf x (X.presheaf.germ V x hV r) =
      residueFieldSheafGerm x V hV ((X.fromSpecResidueField x).app V r) := by
  refine (congrArg (X.presheaf.germ V x hV r • ·) (residueFieldSheafGerm_one x V hV).symm).trans ?_
  rw [germ_smul_residueFieldSheafGerm, mul_one]

/-- For a closed point $x$ the map $\mathcal{O}_{X,x} \to
((i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))})_x$ is surjective: $i_x$ is a closed
immersion. -/
theorem toStalkResidueFieldSheaf_surjective (hx : IsClosed ({x} : Set X)) :
    Function.Surjective (toStalkResidueFieldSheaf x) := by
  have := Scheme.isClosedImmersion_fromSpecResidueField hx
  intro m
  obtain ⟨V, hV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq (residueFieldSheaf x).presheaf m
  obtain ⟨W, hW, hxW, hWV⟩ := exists_isAffineOpen_mem_and_subset hV
  obtain ⟨r, hr⟩ := (X.fromSpecResidueField x).app_surjective W hW
    ((residueFieldSheaf x).presheaf.map (homOfLE hWV).op s)
  refine ⟨X.presheaf.germ W x hxW r, ?_⟩
  rw [toStalkResidueFieldSheaf_germ, hr]
  exact TopCat.Presheaf.germ_res_apply (residueFieldSheaf x).presheaf (homOfLE hWV) x hxW s

/-- The kernel of $\mathcal{O}_{X,x} \to ((i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))})_x$ is
the maximal ideal: a function vanishes at $x$ if and only if its pullback along $i_x$ is zero. -/
theorem ker_toStalkResidueFieldSheaf :
    LinearMap.ker (toStalkResidueFieldSheaf x) = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  symm
  refine (IsLocalRing.maximalIdeal.isMaximal _).eq_of_le ?_ ?_
  · rw [Ideal.ne_top_iff_one, LinearMap.mem_ker]
    intro h
    have h1 : residueFieldSheafGerm x ⊤ trivial 1 = 0 := (one_smul _ _).symm.trans h
    obtain ⟨V, hV, i, i', h2⟩ := TopCat.Presheaf.germ_eq (residueFieldSheaf x).presheaf
      (U := ⊤) (V := ⊤) x trivial trivial (1 : Γ(Spec (X.residueField x), ⊤))
      (0 : Γ(Spec (X.residueField x), ⊤))
      (h1.trans (map_zero _).symm)
    have : Nonempty (X.fromSpecResidueField x ⁻¹ᵁ V) :=
      ⟨⟨IsLocalRing.closedPoint (X.residueField x),
        (congrArg (· ∈ V) (Scheme.fromSpecResidueField_apply x _)).mpr hV⟩⟩
    have h3 : (1 : Γ(Spec (X.residueField x), X.fromSpecResidueField x ⁻¹ᵁ V)) = 0 :=
      (map_one ((Spec (X.residueField x)).presheaf.map ((Opens.map
        (X.fromSpecResidueField x).base).map i).op).hom).symm.trans (h2.trans (map_zero _))
    exact one_ne_zero h3
  · intro a ha
    obtain ⟨V, hV, r, rfl⟩ := TopCat.Presheaf.exists_germ_eq X.presheaf a
    have h : (X.fromSpecResidueField x).app V r = 0 := by
      rw [← basicOpen_eq_bot_iff, ← Scheme.preimage_basicOpen, ← le_bot_iff]
      intro p hp
      have hp' : X.fromSpecResidueField x p ∈ X.basicOpen r := hp
      rw [Scheme.fromSpecResidueField_apply] at hp'
      exact ha ((X.mem_basicOpen r x hV).1 hp')
    rw [LinearMap.mem_ker, toStalkResidueFieldSheaf_germ, h]
    exact map_zero _

/-- For a closed point $x$ of a scheme $X$, the isomorphism of $\mathcal{O}_{X,x}$-modules
$((i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))})_x \cong \kappa(x)$ which sends the germ of
the section $1$ to $1$. -/
def stalkResidueFieldSheafIso (hx : IsClosed ({x} : Set X)) :
    (modulesStalkFunctor X x).obj (residueFieldSheaf x) ≅
      ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x)) :=
  LinearEquiv.toModuleIso
    ((Submodule.quotEquivOfEq _ _ (ker_toStalkResidueFieldSheaf x)).symm.trans
      ((toStalkResidueFieldSheaf x).quotKerEquivOfSurjective
        (toStalkResidueFieldSheaf_surjective x hx))).symm

/-- The isomorphism `stalkResidueFieldSheafIso` sends the germ of the section $1$ to $1$. -/
theorem stalkResidueFieldSheafIso_hom_germ_one (hx : IsClosed ({x} : Set X)) :
    (stalkResidueFieldSheafIso x hx).hom (residueFieldSheafGerm x ⊤ trivial 1) = 1 := by
  have h : (stalkResidueFieldSheafIso x hx).inv (1 : IsLocalRing.ResidueField _) =
      residueFieldSheafGerm x ⊤ trivial 1 :=
    one_smul (X.presheaf.stalk x) (residueFieldSheafGerm x ⊤ trivial 1)
  rw [← h]
  exact Iso.inv_hom_id_apply _ _

/-- For a closed point $x$ of a scheme $X$ and
$S := R(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$, the isomorphism $S_x \cong \kappa(x)$
in $D(\mathcal{O}_{X,x})$: $S$ is $(i_x)_*\mathcal{O}_{\operatorname{Spec}(\kappa(x))}$ in degree
zero (`skyscraperObjIsoSingle`), and the stalk of this sheaf is $\kappa(x)$, the germ of $1$
corresponding to $1$ (`stalkResidueFieldSheafIso`). -/
def derivedStalkSkyscraperObjIso (hx : IsClosed ({x} : Set X)) :
    (modulesStalkFunctor X x).mapDerivedCategory.obj (skyscraperObj X x) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} (X.presheaf.stalk x)) 0).obj
        (ModuleCat.of (X.presheaf.stalk x) (IsLocalRing.ResidueField (X.presheaf.stalk x))) :=
  (modulesStalkFunctor X x).mapDerivedCategory.mapIso (skyscraperObjIsoSingle x hx) ≪≫
    ((modulesStalkFunctor X x).mapDerivedCategorySingleFunctor 0).app _ ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (stalkResidueFieldSheafIso x hx)

end FourierMukai.CompleteIntersection
