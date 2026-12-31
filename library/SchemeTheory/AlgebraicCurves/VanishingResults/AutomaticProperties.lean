/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/AutomaticProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.EtaSheaf
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange
import SchemeTheory.Schemes.ClopenIdempotent

/-!
# Schemes over a field whose global functions are constants

Let $X$ be a scheme over a field $k$ with $H^0(X, \mathcal{O}_X) = k$.  Then $X$ is connected.  If
moreover $X$ is proper of dimension one, then every irreducible component of $X$ has dimension
one.

## Main results

* `AlgebraicGeometry.connectedSpace_of_isIso_globalSections`: $X$ is connected.
* `AlgebraicGeometry.equidimensional_of_isIso_globalSections_of_dimension_one`: $X$ is
  equidimensional.

## References

* [Stacks Project, Tag 0BY5](https://stacks.math.columbia.edu/tag/0BY5)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let $X$ be a scheme over a field $k$ with $k \cong H^0(X, \mathcal{O}_X)$.  Then $X$ is
connected. -/
@[stacks 0BY5 "connectedness", sga "3 VIB 12.3" "connectedness of N"]
theorem connectedSpace_of_isIso_globalSections
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    ConnectedSpace X := by
  have hbij := ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)
  have hne : Nonempty X := by
    by_contra h
    have := not_nonempty_iff.1 h
    have : Subsingleton Γ(X, ⊤) := by
      rw [show (⊤ : X.Opens) = ⊥ from Opens.ext (Subsingleton.elim _ _)]
      infer_instance
    have : Nontrivial Γ(X, ⊤) := hbij.1.nontrivial
    exact not_subsingleton Γ(X, ⊤) inferInstance
  refine connectedSpace_iff_clopen.2 ⟨hne, fun U hU ↦ ?_⟩
  obtain ⟨e, he, rfl⟩ := Scheme.exists_isIdempotentElem_basicOpen_eq U hU
  obtain ⟨a, rfl⟩ := hbij.2 e
  have ha : IsIdempotentElem a := hbij.1 ((map_mul _ a a).trans he)
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 ha with rfl | rfl
  · exact Or.inl (by rw [map_zero, Scheme.basicOpen_zero, Opens.coe_bot])
  · exact Or.inr (by rw [map_one, Scheme.basicOpen_one, Opens.coe_top])

/-- An irreducible component of a connected Noetherian $T_0$ space of dimension one has dimension
one: a component of dimension zero is an open and closed point. -/
private theorem topologicalKrullDim_irreducibleComponent_eq_one {X : Type u} [TopologicalSpace X]
    [T0Space X] [NoetherianSpace X] [ConnectedSpace X] (hX : topologicalKrullDim X = 1)
    (C : Set X) (hC : C ∈ irreducibleComponents X) : topologicalKrullDim C = 1 := by
  refine le_antisymm (hX ▸ topologicalKrullDim_subspace_le X C) (not_lt.1 fun hlt ↦ ?_)
  have h0 : topologicalKrullDim C ≤ 0 := ENat.WithBot.lt_add_one_iff.1 (by simpa using hlt)
  have : IrreducibleSpace C := Subtype.irreducibleSpace hC.1
  let V : IrreducibleCloseds C := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ C, isClosed_univ⟩
  have hspec (x y : C) : x ⤳ y := by
    let W : IrreducibleCloseds C :=
      ⟨closure {x}, isIrreducible_singleton.closure, isClosed_closure⟩
    have hWV : W ≤ V := Set.subset_univ _
    exact specializes_iff_mem_closure.2
      (Order.krullDim_nonpos_iff_forall_isMax.1 h0 W hWV (Set.mem_univ y))
  have : Subsingleton C := ⟨fun x y ↦ ((hspec x y).antisymm (hspec y x)).eq⟩
  obtain ⟨U, hUo, ⟨y, hy⟩, hUC⟩ :=
    NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
  have hU : U = C := hUC.antisymm fun x hx ↦ by
    have hyx : y = x := congrArg Subtype.val (Subsingleton.elim (⟨y, hUC hy⟩ : C) ⟨x, hx⟩)
    exact hyx ▸ hy
  have hC1 : C = Set.univ :=
    IsClopen.eq_univ ⟨isClosed_of_mem_irreducibleComponents C hC, hU ▸ hUo⟩ hC.1.nonempty
  rw [hC1, (Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq, hX] at hlt
  exact lt_irrefl _ hlt

/-- Let $X$ be a proper scheme of dimension one over a field $k$ with $k \cong H^0(X,
\mathcal{O}_X)$.  Then $X$ is equidimensional. -/
@[stacks 0BY5 "equidimensionality"]
theorem equidimensional_of_isIso_globalSections_of_dimension_one
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (hdim : topologicalKrullDim X = 1)
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    TopologicalSpace.Equidimensional X := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : AlgebraicGeometry.IsNoetherian X := { }
  have : ConnectedSpace X := connectedSpace_of_isIso_globalSections k f
  intro C hC D hD
  rw [topologicalKrullDim_irreducibleComponent_eq_one hdim C hC,
    topologicalKrullDim_irreducibleComponent_eq_one hdim D hD]

end AlgebraicGeometry

end
