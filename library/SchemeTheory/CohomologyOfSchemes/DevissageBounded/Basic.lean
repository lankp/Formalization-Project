/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DevissageBounded/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.CohomologyOfSchemes.Devissage

/-!
# Bounded dévissage filtrations of coherent modules

[Stacks, Tag 01YG] and [Stacks, Tag 01YH] both work by taking a coherent module apart along a
finite filtration whose successive quotients are direct images of quasi-coherent ideal sheaves
on integral closed subschemes. The filtration itself is [Stacks, Tag 01YF], which this
repository does not have.

The library's dévissage file already carries the consumer side of 01YG: the induction along a
filtration, and 01YG itself conditional on an explicit hypothesis `hdev` naming 01YF
(`DCAG.AlgebraicGeometry.CoherentDevissage.property_of_forall_hasIdealDevissage`). This file does
three things that file does not.

**1. A filtration predicate that is satisfiable.** The library's `HasIdealDevissage` quantifies the
"quotient is `i_*I`" requirement over *all* of `ℕ`, not over the indices below the cut-off `n`.
Past the cut-off the quotient is the zero module, and the zero module is `i_*0` only once an
integral closed subscheme `i : Z ⟶ X` exists — which needs `X` to have a point, since
`AlgebraicGeometry.IsIntegral` carries `Nonempty`. So `HasIdealDevissage F` is **false for every
module on a scheme with no points**, and `property_of_forall_hasIdealDevissage` — the existing
route to 01YG — cannot be instantiated over such a scheme, even though 01YG itself holds there
by `property_of_iso` alone. That negative is `not_hasIdealDevissage_of_isEmpty` below. The
repair is to bound every index condition by the cut-off, which is what the source's finite
filtration `0 = F_0 ⊂ … ⊂ F_m = F` actually says.

**2. A quotient class as a parameter.** `HasDevissageWith Q F` is the bounded filtration with
every successive quotient in the class `Q`. Taking `Q` to be "isomorphic to the direct image of
a quasi-coherent ideal on an integral closed subscheme" gives the shape 01YG and 01YF speak
about; taking `Q` to be the property `P` under study gives the shape the last paragraph of the
proof of [Stacks, Tag 01YH] uses.

**3. The two-out-of-three hypothesis of 01YH is strictly stronger than the hypotheses of
01YG.** Tag 01YH assumes that in a short exact sequence of coherent modules, any two of the
three terms having `P` forces the third. From that plus `P` on a *single* coherent module,
`P` on the zero module follows — apply the two-out-of-three condition to `0 → G → G → 0 → 0`.
So 01YH's `hzero` need not be assumed, and the whole 01YG engine becomes available inside
01YH's proof. That is `property_terminal_of_twoOutOfThree`.

No `@[stacks]` attribute is attached to anything here: 01YF, 01YG and 01YH all remain open, and
the statements below are either conditional on a filtration or are transport lemmas.

## Main definitions

* `DCAG.AlgebraicGeometry.DevissageBounded.IsIdealPushforward`: the quotient class appearing in
  [Stacks, Tag 01YF] — isomorphic to the direct image of a quasi-coherent ideal sheaf on an
  integral closed subscheme.
* `DCAG.AlgebraicGeometry.DevissageBounded.HasDevissageWith`: a finite filtration by coherent
  submodules, starting at a zero module, whose successive quotients lie in a given class.

## Main results

* `DCAG.AlgebraicGeometry.DevissageBounded.property_of_monoChain_le`: the dévissage induction
  with all hypotheses bounded by the cut-off.
* `DCAG.AlgebraicGeometry.DevissageBounded.property_of_hasDevissageWith`: a property holding on
  the zero module, stable under extensions of coherent modules, and holding on the quotient
  class, holds on anything the class filters.

## Implementation notes

The filtration is carried as a sequence `G : ℕ → X.Modules` with monomorphisms
`f i : G i ⟶ G (i + 1)` and a cut-off `n`, exactly as in `HasIdealDevissage`, so that
the two predicates are comparable term by term and the induction is the plain `Nat.rec`. The only
change is that `Mono (f i)`, coherence of `G i` and of `cokernel (f i)`, and membership of
`cokernel (f i)` in the quotient class are required for `i < n` (resp. `i ≤ n`) rather than for
every `i`. Nothing past the cut-off is constrained, so a filtration can be padded with
identities, which is how `hasIdealDevissageLt_of_isZero` produces one on any scheme.

The successive short exact sequence is built from the constructor as
`ShortComplex.mk (f i) (cokernel.π (f i)) (cokernel.condition (f i))`, for the reason recorded in
the implementation notes of the library's dévissage file: its three terms are syntactically `G i`,
`G (i + 1)` and `cokernel (f i)`, so the extension hypothesis applies with no transport.

In `property_terminal_of_twoOutOfThree` the sequence `G → G → 0` is exact at its middle term
because its second map is `0` and its first is epi, which is `ShortComplex.exact_iff_epi`;
`ShortComplex.exact_iff_mono` does not apply, since the first map is `𝟙 G` and not `0`.

`Set.range` of the underlying map of a closed immersion, which [Stacks, Tag 01YH] uses to say
that an integral closed subscheme is strictly smaller than `Z₀`, is not needed here: the
hypothesis `hproper` of that tag enters only through the filtration hypothesis `hdev`, which is
why `property_of_irreducible_support_of_devissage` assumes neither it nor the closedness and
irreducibility of `Z₀`. Stating the reduction without them makes visible that the whole
geometric content of 01YH sits in `hdev`.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules
open DCAG.AlgebraicGeometry.CoherentDevissage

universe u

namespace DCAG.AlgebraicGeometry.DevissageBounded

variable {X : Scheme.{u}}

/-! ### Bounded dévissage filtrations -/

/-- The class of modules appearing as a successive quotient in [Stacks, Tag 01YF]: those
isomorphic to the direct image of a quasi-coherent ideal sheaf on an integral closed subscheme
of `X`. -/
def IsIdealPushforward (M : X.Modules) : Prop :=
  ∃ (Z : Scheme.{u}) (ι : Z ⟶ X) (_ : IsClosedImmersion ι) (_ : IsIntegral Z)
    (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
    I.toSheafOfModules.IsQuasicoherent ∧
      Nonempty (M ≅ (Scheme.Modules.pushforward ι).obj I.toSheafOfModules)

/-- A finite filtration of `F` by coherent submodules, starting at a zero module, whose
successive quotients all lie in the class `Q`.

The filtration is `G 0 ↪ G 1 ↪ … ↪ G n ≅ F` with `G 0` a zero module. Every condition is bounded
by the cut-off `n`: nothing is required of `G i` or `f i` for `i` beyond it, so a filtration may
be padded with identity maps. This is the shape of the finite filtration
`0 = F_0 ⊂ F_1 ⊂ … ⊂ F_m = F` that [Stacks, Tag 01YF] produces. -/
def HasDevissageWith (Q : X.Modules → Prop) (F : X.Modules) : Prop :=
  ∃ (n : ℕ) (G : ℕ → X.Modules) (f : ∀ i, G i ⟶ G (i + 1)),
    (∀ i, i < n → Mono (f i)) ∧ IsZero (G 0) ∧ (∀ i, i ≤ n → (G i).IsCoherent) ∧
      (∀ i, i < n → (cokernel (f i)).IsCoherent) ∧ Nonempty (G n ≅ F) ∧
      ∀ i, i < n → Q (cokernel (f i))

/-! ### The dévissage induction, bounded -/

variable (P : X.Modules → Prop)

/-- **The dévissage induction with bounded hypotheses.** If `P` holds on the zero module, is
stable under extensions of coherent modules, and holds on every successive quotient
`cokernel (f i)` for `i` below the cut-off, then it holds on every term `G i` of the filtration
up to the cut-off.

This is `DCAG.AlgebraicGeometry.CoherentDevissage.property_of_monoChain` with every hypothesis
restricted to the indices the filtration actually uses. -/
theorem property_of_monoChain_le (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    (n : ℕ) (G : ℕ → X.Modules) (f : ∀ i, G i ⟶ G (i + 1))
    (hmono : ∀ i, i < n → Mono (f i)) (hzeroG : IsZero (G 0))
    (hcoh : ∀ i, i ≤ n → (G i).IsCoherent)
    (hcoker : ∀ i, i < n → (cokernel (f i)).IsCoherent)
    (hP : ∀ i, i < n → P (cokernel (f i))) :
    ∀ i, i ≤ n → P (G i) := by
  intro i
  induction i with
  | zero =>
    intro _
    exact property_of_iso P hzero hext (isZero_terminal.iso hzeroG) isCoherent_terminal hzero
  | succ i ih =>
    intro hi
    exact hext (ShortComplex.mk (f i) (cokernel.π (f i)) (cokernel.condition (f i)))
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel (f i))
        mono_f := hmono i hi
        epi_g := inferInstance }
      (hcoh i (Nat.le_of_lt hi)) (hcoh (i + 1) hi) (hcoker i hi)
      (ih (Nat.le_of_lt hi)) (hP i hi)

/-- **A property transported along a bounded dévissage filtration.** If `P` holds on the zero
module, is stable under extensions of coherent modules, and holds on every coherent module in the
class `Q`, then it holds on every module that `Q` filters. -/
theorem property_of_hasDevissageWith (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    {Q : X.Modules → Prop} (hQ : ∀ M : X.Modules, Q M → M.IsCoherent → P M)
    (F : X.Modules) (hF : HasDevissageWith Q F) : P F := by
  obtain ⟨n, G, f, hmono, hzeroG, hcoh, hcoker, ⟨e⟩, hquot⟩ := hF
  exact property_of_iso P hzero hext e (hcoh n le_rfl)
    (property_of_monoChain_le P hzero hext n G f hmono hzeroG hcoh hcoker
      (fun i hi => hQ _ (hquot i hi) (hcoker i hi)) n le_rfl)

/-- A property closed under isomorphism and holding on ideal pushforwards holds on every module
of the class `IsIdealPushforward`. -/
private theorem property_of_isIdealPushforward (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    (hideal : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      I.toSheafOfModules.IsQuasicoherent →
      P ((Scheme.Modules.pushforward i).obj I.toSheafOfModules))
    {M : X.Modules} (hM : IsIdealPushforward M) (hc : M.IsCoherent) : P M := by
  obtain ⟨Z, ι, hι, hZ, I, hI, ⟨e⟩⟩ := hM
  have := hc
  exact property_of_iso P hzero hext e.symm (isCoherent_of_iso e.symm) (hideal ι I hI)

/-! ### An extension-closed form of the dévissage hypothesis -/

/-- **Dévissability by ideal pushforwards, as the smallest extension-closed class.** A coherent
module is ideal-dévissable when it is zero, or the direct image of a quasi-coherent ideal sheaf
on an integral closed subscheme, or an extension of two ideal-dévissable coherent modules.

This is the form in which a prover of [Stacks, Tag 01YF] should state its conclusion. The
source's proof is a Noetherian induction on the support, and its two reduction steps each end by
splicing two filtrations of the pieces of a short exact sequence into one filtration of the whole
— the step the source performs in the words "splicing them yields one for `F`". Against the
filtration predicate `HasDevissageWith` that splicing is a genuine obligation, requiring
preimages of subobjects along the epimorphism and a comparison of their cokernels. Against this
predicate it is the constructor `ext`, so the Noetherian induction needs only the geometry.

`isIdealDevissable_of_hasIdealDevissageLt` shows this is implied by — hence no stronger than —
the filtration form, and `property_of_forall_isIdealDevissable` shows it is already enough to
conclude [Stacks, Tag 01YG]. -/
inductive IsIdealDevissable : X.Modules → Prop
  /-- A zero coherent module is ideal-dévissable. -/
  | zero {F : X.Modules} (hF : IsZero F) (hc : F.IsCoherent) : IsIdealDevissable F
  /-- The direct image of a quasi-coherent ideal sheaf on an integral closed subscheme is
  ideal-dévissable. -/
  | ideal {F : X.Modules} (hF : IsIdealPushforward F) (hc : F.IsCoherent) :
      IsIdealDevissable F
  /-- An extension of ideal-dévissable coherent modules is ideal-dévissable. -/
  | ext (S : ShortComplex X.Modules) (hS : S.ShortExact)
      (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
      (hd₁ : IsIdealDevissable S.X₁) (hd₃ : IsIdealDevissable S.X₃) :
      IsIdealDevissable S.X₂

/-- The zero module is ideal-dévissable on every scheme, with no point needed. Contrast
`not_hasIdealDevissage_of_isEmpty`. -/
theorem isIdealDevissable_terminal : IsIdealDevissable (⊤_ X.Modules) :=
  .zero isZero_terminal isCoherent_terminal

/-- **A property transported along ideal-dévissability.** This is the recursor of
`IsIdealDevissable` read as the dévissage principle. -/
theorem property_of_isIdealDevissable (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    (hideal : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      I.toSheafOfModules.IsQuasicoherent →
      P ((Scheme.Modules.pushforward i).obj I.toSheafOfModules))
    {F : X.Modules} (hF : IsIdealDevissable F) : P F := by
  induction hF with
  | zero h _ =>
    exact property_of_iso P hzero hext (isZero_terminal.iso h) isCoherent_terminal hzero
  | ideal h hc => exact property_of_isIdealPushforward P hzero hext hideal h hc
  | ext S hS h₁ h₂ h₃ _ _ ih₁ ih₃ => exact hext S hS h₁ h₂ h₃ ih₁ ih₃

/-- **[Stacks, Tag 01YG], conditional on the extension-closed form of [Stacks, Tag 01YF].** This
is the weakest of the three conditional forms of 01YG in this repository: its hypothesis is
implied by that of `property_of_forall_hasIdealDevissageLt`, which is in turn implied by that of
the original `property_of_forall_hasIdealDevissage`. -/
theorem property_of_forall_isIdealDevissable
    (hdev : ∀ F : X.Modules, F.IsCoherent → IsIdealDevissable F)
    (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    (hideal : ∀ {Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i] [IsIntegral Z]
      (I : (SheafOfModules.unit Z.ringCatSheaf).Submodule),
      I.toSheafOfModules.IsQuasicoherent →
      P ((Scheme.Modules.pushforward i).obj I.toSheafOfModules)) :
    ∀ F : X.Modules, F.IsCoherent → P F :=
  fun F hF => property_of_isIdealDevissable P hzero hext hideal (hdev F hF)

end DCAG.AlgebraicGeometry.DevissageBounded

end

end
