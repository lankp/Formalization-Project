/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/VanishingResults/AutomaticProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Mathlib.Topology.NoetherianSpace
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Topology.GDelta.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.CohomologyOfSchemes.GlobalGeneration.ZeroDimensionalSupport
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Mathlib.RingTheory.KrullDimension.Module
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.Topology.Dimension.Krull
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Preliminaries.SheavesOfModules.Support
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange

/-!
# Automatic properties of proper curves

Let `X` be a proper scheme of dimension one over a field `k`. If every global regular function
on `X` comes from `k`, then `X` is connected, Cohen-Macaulay and equidimensional.

## Main results

* `AlgebraicGeometry.connectedSpace_of_isIso_globalSections` proves connectedness.
* `AlgebraicGeometry.equidimensional_of_isIso_globalSections_of_dimension_one` proves
  equidimensionality.

## Implementation notes

The equality `H^0(X, O_X) = k` is expressed canonically by requiring the homomorphism from `k`
to `Gamma(X, top)` induced by the structure morphism to be an isomorphism. The standard
identification of the global sections of `Spec k` with `k` is included explicitly in this map.
Connectedness does not use properness or the dimension hypothesis, so that conclusion is stated
under the weaker hypotheses it needs. The Cohen-Macaulay and equidimensional conclusions retain
the properness and dimension-one hypotheses.

## References

* [Stacks Project, Tag 0BY5](https://stacks.math.columbia.edu/tag/0BY5)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.CoherentSubquotients

private theorem one_ne_zero_sections_of_nonempty_open (X : Scheme.{u})
    (U : X.Opens) (hU : (U : Set X).Nonempty) :
    (1 : Γ(X, U)) ≠ 0 := by
  intro h
  obtain ⟨x, hx⟩ := hU
  have h' := congrArg (fun s : Γ(X, U) => X.presheaf.germ U x hx s) h
  have hzero : (1 : X.presheaf.stalk x) = 0 := by simpa only [map_one, map_zero] using h'
  exact one_ne_zero hzero

private theorem connectedSpace_of_globalSections_no_idempotents
    (X : Scheme.{u}) [Nonempty X]
    (hidem : ∀ s : Γ(X, ⊤), s * s = s → s = 0 ∨ s = 1) :
    ConnectedSpace X := by
  rw [connectedSpace_iff_clopen]
  refine ⟨inferInstance, ?_⟩
  intro U hU
  let Uo : X.Opens := ⟨U, hU.isOpen⟩
  let V : X.Opens := ⟨Uᶜ, hU.isClosed.isOpen_compl⟩
  let W : Bool → X.Opens := fun b => if b then V else Uo
  have hcover : (⊤ : X.Opens) ≤ iSup W := by
    rw [IsConcreteLE.le_iff]
    intro x hx
    by_cases hxU : x ∈ U
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨false, by simpa [W, Uo] using hxU⟩
    · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨true, by simpa [W, V] using hxU⟩
  let sf : (b : Bool) → Γ(X, W b) := fun b => if b then 0 else 1
  have hsub : ∀ i j, i ≠ j → Subsingleton Γ(X, W i ⊓ W j) := by
    intro i j hij
    have h : W i ⊓ W j = ⊥ := by
      apply TopologicalSpace.Opens.ext
      cases i <;> cases j <;> simp_all [W, Uo, V]
    rw [h]
    exact inferInstance
  have hcompat : TopCat.Presheaf.IsCompatible X.presheaf W sf := by
    intro i j
    cases i <;> cases j
    · simp [W, sf]
    · exact (hsub false true (by simp)).elim _ _
    · exact (hsub true false (by simp)).elim _ _
    · simp [W, sf]
  obtain ⟨s, hs, -⟩ := X.sheaf.existsUnique_gluing'
    (U := W) (V := ⊤) (iUV := fun i => homOfLE (le_top)) hcover sf hcompat
  have hs_idem : s * s = s := by
    apply X.sheaf.eq_of_locally_eq' W ⊤ (fun _ => homOfLE (le_top)) hcover
    intro b
    rw [map_mul, hs b]
    cases b
    · exact one_mul _
    · exact zero_mul _
  rcases hidem s hs_idem with hs0 | hs1
  · left
    ext x
    constructor
    · intro hx
      have hone : (1 : Γ(X, Uo)) = 0 := by
        calc
          1 = X.presheaf.map (homOfLE (le_top : Uo ≤ ⊤)).op s := (hs false).symm
          _ = 0 := by simp [hs0]
      exact False.elim <| one_ne_zero_sections_of_nonempty_open X Uo ⟨x, hx⟩ hone
    · intro hx
      exact hx.elim
  · right
    ext x
    constructor
    · intro _
      trivial
    · intro _
      by_contra hxU
      have hzero : (0 : Γ(X, V)) = 1 := by
        calc
          0 = X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op s := (hs true).symm
          _ = 1 := by simp [hs1]
      have hxV : x ∈ (V : Set X) := by simpa [V] using hxU
      exact one_ne_zero_sections_of_nonempty_open X V ⟨x, hxV⟩ hzero.symm

/-- A space of Krull dimension one has no zero-dimensional full subspace. -/
private theorem false_of_topologicalKrullDim_univ_le_zero {X : Type u} [TopologicalSpace X]
    (hX : topologicalKrullDim X = 1) (h : topologicalKrullDim (Set.univ : Set X) ≤ 0) :
    False := by
  rw [IsHomeomorph.topologicalKrullDim_eq _ (Homeomorph.Set.univ X).isHomeomorph, hX] at h
  norm_num at h

-- The additional imports introduce an alternative quiver instance. Keep the morphism
-- binders in the public statements elaborated exactly as in the statement of Tag 0BY5.
/-- **Stacks Project, Tag 0BY5.** A scheme over a field whose only global regular functions
are constants is connected. -/
@[stacks 0BY5 "connectedness", sga "3 VIB 12.3" "connectedness of N"]
theorem connectedSpace_of_isIso_globalSections
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    ConnectedSpace X := by
  have : Nonempty X := by
    by_contra hne
    let : IsEmpty X := not_nonempty_iff.mp hne
    have htop : (⊤ : X.Opens) = ⊥ := by
      apply TopologicalSpace.Opens.ext
      ext x
      exact isEmptyElim x
    have : Subsingleton (Γ(X, ⊤)) := by
      rw [htop]
      infer_instance
    let g := (Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop
    let φ : k →+* Γ(X, ⊤) := g.hom
    have hφ : φ 1 = φ 0 := Subsingleton.elim _ _
    have h10 : (1 : k) = 0 := by
      have hinj : Function.Injective φ := (ConcreteCategory.bijective_of_isIso g).1
      apply hinj
      simpa using hφ
    exact one_ne_zero h10
  apply connectedSpace_of_globalSections_no_idempotents X
  intro s hs
  let φ : k →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom
  have hbij := ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)
  have hφinj : Function.Injective φ := hbij.1
  obtain ⟨a, hφa⟩ := hbij.2 s
  have ha : a * a = a := by
    apply hφinj
    rw [map_mul, hφa, hs]
  have hfactor : a * (a - 1) = 0 := by
    calc
      a * (a - 1) = a * a - a := by ring
      _ = 0 := by rw [ha]; ring
  rcases mul_eq_zero.mp hfactor with ha0 | ha1
  · left
    calc
      s = φ a := hφa.symm
      _ = φ 0 := by rw [ha0]
      _ = 0 := map_zero φ
  · right
    have haone : a = 1 := sub_eq_zero.mp ha1
    calc
      s = φ a := hφa.symm
      _ = φ 1 := by rw [haone]
      _ = 1 := map_one φ

private theorem irreducibleComponent_dim_one_of_connected_dim_one
    {X : Type u} [TopologicalSpace X] [T0Space X] [NoetherianSpace X]
    [ConnectedSpace X] (hX : topologicalKrullDim X = 1)
    (C : Set X) (hC : C ∈ irreducibleComponents X) :
    topologicalKrullDim C = 1 := by
  have hCdim : topologicalKrullDim C ≤ 1 := by
    calc
      topologicalKrullDim C ≤ topologicalKrullDim X := topologicalKrullDim_subspace_le X C
      _ = 1 := hX
  have hCnonempty : C.Nonempty := hC.1.nonempty
  have hCnotzero : ¬ topologicalKrullDim C ≤ 0 := by
    intro hCzero
    let : IrreducibleSpace C := Subtype.irreducibleSpace hC.1
    have hmax := (Order.krullDim_nonpos_iff_forall_isMax.mp hCzero)
    have hclosure_eq_univ : ∀ x : C, closure ({x} : Set C) = Set.univ := by
      intro x
      let A : IrreducibleCloseds C :=
        ⟨closure ({x} : Set C), isIrreducible_singleton.closure, isClosed_closure⟩
      let B : IrreducibleCloseds C :=
        ⟨Set.univ, IrreducibleSpace.isIrreducible_univ C, isClosed_univ⟩
      have hAmax : IsMax A := hmax A
      have hAB : A ≤ B := Set.subset_univ _
      have hBA : B ≤ A := hAmax hAB
      have hEq : A = B := le_antisymm hAB hBA
      have hEq := congrArg (fun Z : IrreducibleCloseds C => (Z : Set C)) hEq
      simpa [A, B] using hEq
    have hsub : Subsingleton C := by
      refine ⟨fun x y => ?_⟩
      have hyx : y ⤳ x := specializes_iff_mem_closure.mpr (by rw [hclosure_eq_univ y]; simp)
      have hxy : x ⤳ y := specializes_iff_mem_closure.mpr (by rw [hclosure_eq_univ x]; simp)
      exact (hxy.antisymm hyx).eq
    have hopen : IsOpen C := by
      obtain ⟨U, hUopen, hUnonempty, hUC⟩ :=
        NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent C hC
      have hUC' : C ⊆ U := by
        intro x hx
        obtain ⟨y, hy⟩ := hUnonempty
        have hxy : (⟨x, hx⟩ : C) = ⟨y, hUC hy⟩ := Subsingleton.elim _ _
        have hxy' : x = y := congrArg Subtype.val hxy
        simpa [hxy'] using hy
      have hEq : U = C := Set.Subset.antisymm hUC hUC'
      exact hEq ▸ hUopen
    have hclosed : IsClosed C := isClosed_of_mem_irreducibleComponents C hC
    have hclopen : IsClopen C := ⟨hclosed, hopen⟩
    obtain hCempty | hCuniv :=
      (connectedSpace_iff_clopen.mp (inferInstance : ConnectedSpace X)).2 C hclopen
    · exact hCnonempty.ne_empty hCempty
    · rw [hCuniv] at hCzero
      exact false_of_topologicalKrullDim_univ_le_zero hX hCzero
  have hdeq : topologicalKrullDim C = 1 := by
    cases hdim : topologicalKrullDim C with
    | bot =>
        apply False.elim
        apply hCnotzero
        rw [hdim]
        norm_num
    | coe e =>
        cases e with
        | top =>
            apply False.elim
            have hlt' : (1 : ℕ∞) < ⊤ := WithTop.coe_lt_top (1 : ℕ)
            have hlt : (1 : WithBot ℕ∞) < (↑(⊤ : ℕ∞) : WithBot ℕ∞) :=
              WithBot.coe_lt_coe.mpr hlt'
            have hle := hCdim
            rw [hdim] at hle
            exact (not_le_of_gt hlt) hle
        | coe n =>
            cases n with
            | zero =>
                apply False.elim
                apply hCnotzero
                rw [hdim]
                norm_num
            | succ n =>
                have hn : n = 0 := by
                  have hnle : n + 1 ≤ 1 := by
                    have hle := hCdim
                    rw [hdim] at hle
                    norm_cast at hle
                  omega
                subst n
                simp
  exact hdeq

/-- **Stacks Project, Tag 0BY5.** A proper one-dimensional scheme over a field whose only
global regular functions are constants is equidimensional. -/
@[stacks 0BY5 "equidimensionality"]
theorem equidimensional_of_isIso_globalSections_of_dimension_one
    (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsProper f] (hdim : topologicalKrullDim X = 1)
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    TopologicalSpace.Equidimensional X := by
  let : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  let : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  let : AlgebraicGeometry.IsNoetherian X := AlgebraicGeometry.IsNoetherian.mk
  let : NoetherianSpace X := inferInstance
  let : ConnectedSpace X := connectedSpace_of_isIso_globalSections k f
  intro C hC D hD
  rw [irreducibleComponent_dim_one_of_connected_dim_one hdim C hC,
    irreducibleComponent_dim_one_of_connected_dim_one hdim D hD]

end AlgebraicGeometry

end
