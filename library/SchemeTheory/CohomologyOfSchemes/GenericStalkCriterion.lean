/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/GenericStalkCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.IrreducibleSupportCriterion

/-!
# A property of coherent modules from one module for each integral closed subscheme

Let `X` be a Noetherian scheme and `P` a property of the coherent modules on `X` which holds for
every term of a short exact sequence if it holds for the two others.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.property_of_isCoherent_of_generic_stalk`: a criterion
  for `P` to hold for all coherent modules, if `P` holds for the zero module.
* `AlgebraicGeometry.CoherentDevissage.property_of_isCoherent_of_generic_stalk_of_nonempty`: the
  criterion for nonempty `X`.

## References

* [Stacks Project, Tag 01YI](https://stacks.math.columbia.edu/tag/01YI)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open _root_.AlgebraicGeometry.ClosedImmersionCoherentImage
  (isCoherent_ideal isCoherent_pushforward_ideal)

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

/-- The image of the generic point of an integral closed subscheme is the generic point of its
image. -/
private theorem isGenericPoint_genericPoint_range {X Z : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] [IsIntegral Z] :
    IsGenericPoint (i (genericPoint Z)) (Set.range i.base) := by
  have h := (genericPoint_spec Z).image i.continuous
  rwa [Set.image_univ, i.isClosedEmbedding.isClosed_range.closure_eq] at h

/-- Under the hypotheses of the criterion, `P` holds for the coherent modules with support in an
irreducible closed subset. -/
private theorem property_of_supp_subset_of_generic_stalk
    (X : Scheme.{u}) [IsNoetherian X] (P : X.Modules → Prop)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      _root_.SheafOfModules.IsCoherent S.X₁ → _root_.SheafOfModules.IsCoherent S.X₂ →
      _root_.SheafOfModules.IsCoherent S.X₃ →
      ((P S.X₁ ∧ P S.X₂ → P S.X₃) ∧
        (P S.X₁ ∧ P S.X₃ → P S.X₂) ∧
        (P S.X₂ ∧ P S.X₃ → P S.X₁)))
    (hgeneric : ∀ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i → IsIntegral Z →
      ∀ ξ : X, IsGenericPoint ξ (Set.range i.base) →
      ∃ G : X.Modules, _root_.SheafOfModules.IsCoherent G ∧
        SheafOfModules.supp G = Set.range i.base ∧
        DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G ξ ∧
        (letI : Module (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) G.val ξ
         Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1) ∧
        P G) :
    ∀ T : TopologicalSpace.Closeds X, IsIrreducible (T : Set X) →
      ∀ F : X.Modules, _root_.SheafOfModules.IsCoherent F →
        SheafOfModules.supp F ⊆ (T : Set X) → P F := by
  intro T
  refine (wellFounded_lt : WellFounded ((· < ·) :
    TopologicalSpace.Closeds X → TopologicalSpace.Closeds X → Prop)).induction
      (C := fun T => IsIrreducible (T : Set X) → ∀ F : X.Modules,
        _root_.SheafOfModules.IsCoherent F →
        SheafOfModules.supp F ⊆ (T : Set X) → P F) T ?_
  intro T ih hT
  obtain ⟨W, i, hci, hint, hrange⟩ :=
    IrreducibleDevissage.exists_isIntegral_isClosedImmersion_range_eq T hT
  have : IsClosedImmersion i := hci
  have : IsIntegral W := hint
  have hηgen : IsGenericPoint (i (genericPoint W)) (T : Set X) := by
    simpa [hrange] using isGenericPoint_genericPoint_range i
  refine IrreducibleSupportDevissage.property_of_irreducible_support X (T : Set X)
    T.isClosed (i (genericPoint W)) hηgen P hexact ?_ ?_
  · intro Z' i' hci' hint' hlt I hI
    have hclosed' : IsClosed (Set.range i'.base) := i'.isClosedEmbedding.isClosed_range
    exact ih ⟨Set.range i'.base, hclosed'⟩ hlt (isGenericPoint_genericPoint_range i').isIrreducible
      _ (isCoherent_pushforward_ideal i' I)
      (supp_pushforward_subset_range i' I.toSheafOfModules)
  · obtain ⟨G, hGc, hGs, hGann, hGlen, hGP⟩ :=
      hgeneric W i hci hint (i (genericPoint W)) (by rw [hrange]; exact hηgen)
    exact ⟨G, hGc, hGs.trans hrange, hGann, hGlen, hGP⟩

/-- Let `X` be a Noetherian scheme and `P` a property of the coherent modules on `X` which holds for
the zero module, and for every term of a short exact sequence if it holds for the two others.
Suppose that for every integral closed subscheme with generic point `ξ` there is a coherent module
with this support for which `P` holds and whose stalk at `ξ` is annihilated by the maximal ideal and
of length one.  Then `P` holds for all coherent modules. -/
public theorem property_of_isCoherent_of_generic_stalk
    (X : Scheme.{u}) [IsNoetherian X] (P : X.Modules → Prop)
    (hzero : P (⊤_ X.Modules))
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      _root_.SheafOfModules.IsCoherent S.X₁ → _root_.SheafOfModules.IsCoherent S.X₂ →
      _root_.SheafOfModules.IsCoherent S.X₃ →
      ((P S.X₁ ∧ P S.X₂ → P S.X₃) ∧
        (P S.X₁ ∧ P S.X₃ → P S.X₂) ∧
        (P S.X₂ ∧ P S.X₃ → P S.X₁)))
    (hgeneric : ∀ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i → IsIntegral Z →
      ∀ ξ : X, IsGenericPoint ξ (Set.range i.base) →
      ∃ G : X.Modules, _root_.SheafOfModules.IsCoherent G ∧
        SheafOfModules.supp G = Set.range i.base ∧
        DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G ξ ∧
        (letI : Module (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) G.val ξ
         Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1) ∧
        P G) :
    ∀ F : X.Modules, _root_.SheafOfModules.IsCoherent F → P F := by
  refine property_of_isCoherent X P hzero
    (fun S hS h1 h2 h3 hp1 hp3 => (hexact S hS h1 h2 h3).2.1 ⟨hp1, hp3⟩) ?_
  intro Z i hci hint I hI
  have : I.toSheafOfModules.IsQuasicoherent := hI
  have hclosed : IsClosed (Set.range i.base) := i.isClosedEmbedding.isClosed_range
  exact property_of_supp_subset_of_generic_stalk X P hexact hgeneric
    ⟨Set.range i.base, hclosed⟩ (isGenericPoint_genericPoint_range i).isIrreducible _
    (isCoherent_pushforward_ideal i I)
    (supp_pushforward_subset_range i I.toSheafOfModules)

/-- **Stacks 01YI.** Let `X` be a nonempty Noetherian scheme and `P` a property of the coherent
modules on `X` which holds for every term of a short exact sequence if it holds for the two others.
Suppose that for every integral closed subscheme with generic point `ξ` there is a coherent module
with this support for which `P` holds and whose stalk at `ξ` is annihilated by the maximal ideal and
of length one.  Then `P` holds for all coherent modules. -/
@[stacks 01YI]
public theorem property_of_isCoherent_of_generic_stalk_of_nonempty
    (X : Scheme.{u}) [IsNoetherian X] (hX : Nonempty X) (P : X.Modules → Prop)
    (hexact : ∀ S : ShortComplex X.Modules, S.ShortExact →
      _root_.SheafOfModules.IsCoherent S.X₁ → _root_.SheafOfModules.IsCoherent S.X₂ →
      _root_.SheafOfModules.IsCoherent S.X₃ →
      ((P S.X₁ ∧ P S.X₂ → P S.X₃) ∧
        (P S.X₁ ∧ P S.X₃ → P S.X₂) ∧
        (P S.X₂ ∧ P S.X₃ → P S.X₁)))
    (hgeneric : ∀ (Z : Scheme.{u}) (i : Z ⟶ X), IsClosedImmersion i → IsIntegral Z →
      ∀ ξ : X, IsGenericPoint ξ (Set.range i.base) →
      ∃ G : X.Modules, _root_.SheafOfModules.IsCoherent G ∧
        SheafOfModules.supp G = Set.range i.base ∧
        DCAG.ClosedImmersion.StalkKilledByMaximalIdeal G ξ ∧
        (letI : Module (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) :=
          PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
            (R := X.presheaf) G.val ξ
         Module.length (X.presheaf.stalk ξ) (G.presheaf.stalk ξ) = 1) ∧
        P G) :
    ∀ F : X.Modules, _root_.SheafOfModules.IsCoherent F → P F := by
  obtain ⟨x⟩ := hX
  obtain ⟨W, i, hci, hint, _⟩ :=
    IrreducibleDevissage.exists_isIntegral_isClosedImmersion_range_eq
      (⟨closure ({x} : Set X), isClosed_closure⟩ : TopologicalSpace.Closeds X)
      isIrreducible_singleton.closure
  have : IsClosedImmersion i := hci
  have : IsIntegral W := hint
  obtain ⟨G, hGc, -, -, -, hGP⟩ :=
    hgeneric W i hci hint (i (genericPoint W)) (isGenericPoint_genericPoint_range i)
  exact property_of_isCoherent_of_generic_stalk X P
    (IrreducibleSupportDevissage.property_terminal_of_property X P hexact hGc hGP)
    hexact hgeneric

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
