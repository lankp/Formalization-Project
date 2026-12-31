/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/Morphisms/Unramified.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic

/-!
# Stalkwise unramifiedness of a morphism of schemes

For a morphism locally of finite type to a locally Noetherian scheme, unramifiedness at a point can
be read off the induced homomorphism of local rings: it is formal unramifiedness of that
homomorphism. A morphism is stalkwise unramified when it is stalkwise unramified at every point of
its source. This agrees with the affine-neighbourhood notion of unramifiedness.

## Main definitions

* `AlgebraicGeometry.StalkwiseUnramifiedAt`: a locally finite type morphism to a locally Noetherian
  scheme is unramified at `x` if its map on local rings at `x` is unramified.
* `AlgebraicGeometry.StalkwiseUnramified`: a locally finite type morphism to a locally Noetherian
  scheme is unramified if it is unramified at every point of its source.

## Main results

* `AlgebraicGeometry.unramifiedAt_iff_morphisms_unramifiedAt`: for a locally finite type morphism to
  a locally Noetherian scheme, the stalk-theoretic definition of unramifiedness at a point agrees
  with the affine-neighbourhood definition.

## References

* [Stacks Project, Tag 024N](https://stacks.math.columbia.edu/tag/024N)
* [Stacks Project, Tag 039J](https://stacks.math.columbia.edu/tag/039J)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- A locally finite type morphism to a locally Noetherian scheme is unramified at `x` if its map on
local rings at `x` is unramified. -/
@[stacks 024N "part (1)"]
abbrev StalkwiseUnramifiedAt {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian Y]
    [LocallyOfFiniteType f] (x : X) : Prop :=
  let _ : Algebra (Y.presheaf.stalk (f x)) (X.presheaf.stalk x) := (f.stalkMap x).hom.toAlgebra
  Algebra.FormallyUnramified (Y.presheaf.stalk (f x)) (X.presheaf.stalk x)

/-- A locally finite type morphism to a locally Noetherian scheme is unramified if it is unramified
at every point of its source. -/
@[stacks 024N "part (2)"]
class StalkwiseUnramified {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian Y]
    [LocallyOfFiniteType f] : Prop where
  /-- The morphism is stalkwise unramified at every point of its source. -/
  unramifiedAt (x : X) : StalkwiseUnramifiedAt f x

private theorem StalkwiseUnramifiedAt.unramifiedAt_aux {X Y : Scheme.{u}} {f : X ⟶ Y}
    [LocallyOfFiniteType f] {x : X} {U : TopologicalSpace.Opens ↥Y} (hU : U ∈ Y.affineOpens)
    {V : TopologicalSpace.Opens ↥X} (hV : V ∈ X.affineOpens) (hxV : x ∈ ↑V)
    (hVU : ↑V ⊆ ⇑f ⁻¹' U.carrier) {r : ↑Γ(X, V)}
    (hr : r ∉ (IsAffineOpen.primeIdealOf hV ⟨x, hxV⟩).asIdeal) (e : X.basicOpen r ≤ f ⁻¹ᵁ U) :
    let _ : Algebra ↑Γ(Y, U) ↑Γ(X, V) :=
      (CommRingCat.Hom.hom (Scheme.Hom.appLE f U V hVU)).toAlgebra
    ∀ [_hur : Algebra.Unramified (↑Γ(Y, U)) (Localization.Away r)], UnramifiedAt f x := by
  intro _ hur
  refine ⟨X.basicOpen r, hV.basicOpen r, ?_, U, hU, e, ?_⟩
  · change (⟨x, hxV⟩ : V).1 ∈ X.basicOpen r
    rw [← hV.fromSpec_primeIdealOf ⟨x, hxV⟩]
    change hV.primeIdealOf ⟨x, hxV⟩ ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen r
    rw [hV.fromSpec_preimage_basicOpen]
    change r ∉ (hV.primeIdealOf ⟨x, hxV⟩).asIdeal; exact hr
  · have := hV.isLocalization_basicOpen r
    let : Algebra Γ(Y, U) Γ(X, X.basicOpen r) :=
      (f.appLE U (X.basicOpen r) e).hom.toAlgebra
    refine ⟨?_, f.finiteType_appLE hU (hV.basicOpen r) e⟩
    have hur' := hur.formallyUnramified
    rw [← RingHom.formallyUnramified_algebraMap] at hur'
    rw [← RingHom.formallyUnramified_algebraMap]
    convert! RingHom.FormallyUnramified.respectsIso.1 _
      (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).toRingEquiv hur'
    ext; dsimp
    rw [IsScalarTower.algebraMap_apply Γ(Y, U) Γ(X, V) (Localization _),
      (IsLocalization.algEquiv (.powers r) _ Γ(X, X.basicOpen r)).commutes]
    change (f.appLE U (X.basicOpen r) e).hom _ =
      (X.presheaf.map (homOfLE (X.basicOpen_le r)).op).hom ((f.appLE U V hVU).hom _)
    have happ := f.appLE_map hVU (homOfLE (X.basicOpen_le r)).op
    exact DFunLike.congr_fun (CommRingCat.hom_ext_iff.mp happ.symm) _

/-- For a locally finite type morphism to a locally Noetherian scheme, unramifiedness of the stalk
map at a point extends to an affine neighbourhood. -/
private theorem StalkwiseUnramifiedAt.unramifiedAt {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsLocallyNoetherian Y] [LocallyOfFiniteType f] (x : X) (H : StalkwiseUnramifiedAt f x) :
    UnramifiedAt f x := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (f x)) isOpen_univ
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hxU (U.2.preimage f.continuous)
  have := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.IsUnramifiedAt Γ(Y, U) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
    (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mp H
  obtain ⟨r, hr, hur⟩ := Algebra.exists_unramified_of_isUnramifiedAt (R := Γ(Y, U))
    (hV.primeIdealOf ⟨x, hxV⟩).asIdeal
  let e : X.basicOpen r ≤ f ⁻¹ᵁ U := (X.basicOpen_le r).trans hVU
  exact StalkwiseUnramifiedAt.unramifiedAt_aux hU hV hxV hVU hr e

/-- For a locally finite type morphism to a locally Noetherian scheme, the stalk-theoretic
definition of unramifiedness at a point agrees with the affine-neighbourhood definition. -/
@[stacks 039J]
lemma unramifiedAt_iff_morphisms_unramifiedAt
    {X Y : Scheme.{u}} (f : X ⟶ Y) [IsLocallyNoetherian Y]
    [LocallyOfFiniteType f] (x : X) :
    StalkwiseUnramifiedAt f x ↔ UnramifiedAt f x := by
  refine ⟨StalkwiseUnramifiedAt.unramifiedAt f x, ?_⟩
  rintro ⟨V, hV, hxV, U, hU, hVU, H⟩
  algebraize [(f.appLE U V hVU).hom]
  have : Algebra.FormallyUnramified Γ(Y, U) Γ(X, V) := H.formallyUnramified
  exact (formallyUnramified_stalkMap_iff U hU V hV hVU hxV).mpr
    (Algebra.FormallyUnramified.comp Γ(Y, U) Γ(X, V) _)

end AlgebraicGeometry
