/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissage/Devissage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.CohomologyOfSchemes.Coherence

/-!
# The dévissage engine for properties of coherent modules

[Stacks, Tag 01YG] asserts that a property `P` of coherent modules on a Noetherian scheme `X`
holds for every coherent module as soon as

1. `P` holds for the zero module,
2. `P` is stable under extensions of coherent modules, and
3. `P` holds for `i_* I` whenever `i : Z ⟶ X` is a closed immersion with `Z` integral and
   `I ⊆ 𝒪_Z` is a quasi-coherent ideal.

That statement is **not** proved here. What is proved here is the whole inductive half of its
proof: conditions (1)–(3) propagate `P` along any finite filtration whose successive quotients
are of the shape in (3). The one remaining input is the *existence* of such a filtration, which
is [Stacks, Tag 01YF]; `property_of_forall_hasIdealDevissage` states 01YG with exactly that
existence statement added as a hypothesis, so what 01YG still owes is isolated in a single
named assumption. See the implementation notes for why that assumption is not discharged.

A point worth recording, because the source leaves it implicit: `P` is an arbitrary predicate
on modules, with **no** invariance under isomorphism assumed. Invariance is not needed as an
extra hypothesis — it is a consequence of (1) and (2), applied to the short exact sequence
`0 → F → G → 0` attached to an isomorphism `F ≅ G`, and that is `property_of_iso` below. Every
later step uses it, since filtrations only ever produce quotients isomorphic to, not equal to,
the modules the hypotheses speak about.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissage.property_of_iso`: a property satisfying (1) and (2)
  is invariant under isomorphism of coherent modules.

## Implementation notes

**What is missing, precisely.** [Stacks, Tag 01YF] — every nonzero coherent module on a
Noetherian scheme has a filtration with quotients `i_{Z,*} I` — is not available in this
repository. Its proof needs, in turn: that the support of a coherent module is
closed; that a coherent module killed by the ideal of a closed subscheme is the direct image of
a coherent module on that subscheme ([Stacks, Tag 01PD]); the generic points of the irreducible
components of the support; and Noetherian induction on closed subsets of `X`. None of those
four are present. The Noetherian hypothesis of 01YG is used *only* through 01YF, which is why
`property_of_forall_hasIdealDevissage` does not assume `[IsNoetherian X]`: the statement proved
here is strictly more general than the tag's, and adding the instance would leave it unused.

**Shape of the filtration data.** A filtration is carried as a sequence `G : ℕ → X.Modules`
together with monomorphisms `f i : G i ⟶ G (i + 1)`, rather than as a chain of subobjects. The
short exact sequence that hypothesis (2) consumes is then built by hand as
`ShortComplex.mk (f i) (cokernel.π (f i)) (cokernel.condition (f i))`, whose three terms are
*syntactically* `G i`, `G (i + 1)` and `cokernel (f i)`, so `hext` applies with no transport.
Mathlib's ready-made `ShortComplex.cokernelSequence` is deliberately **not** used: it is an
unexposed `def`, so neither `Mono (cokernelSequence f).f` nor `Epi (cokernelSequence f).g` is
synthesizable here even with `[Mono f]` in context, and rewriting by the `@[simps]` equations
`cokernelSequence_f` / `cokernelSequence_g` leaves goals that `infer_instance` then fails on.
Building the complex from the constructor makes both instances projections of a constructor
application, which reduce. Exactness comes from `ShortComplex.exact_of_g_is_cokernel` applied
to `cokernelIsCokernel`. Making the filtration a chain of `Subobject`s instead would force an
explicit comparison at every step. The sequence is indexed by all of `ℕ` with a cut-off `n`,
rather than by `Fin (n + 1)`, so that the induction is the plain `Nat.rec` and no index
arithmetic appears.

**Coherence of the quotients is carried as data.** `HasIdealDevissage` asks for
`(cokernel (f i)).IsCoherent` explicitly. It would follow from coherence of `G i` and
`G (i + 1)` — a quotient of a coherent module by a coherent submodule is coherent — but that is
[Stacks, Tag 01BX] for the two-out-of-three property of coherence in a short exact sequence,
which this repository does not have either; and 01YF produces the quotients as direct images of
coherent modules, so it delivers their coherence along with the filtration. Asking for it is
therefore free at the point of use, and avoids importing a second missing theorem.

**Transparency gotchas.** `IsZero (⊤_ X.Modules)` is not found by instance search or by
`exact?`: the terminal object of an abelian category is a zero object, but only through
`terminalIsTerminal.uniqueUpToIso HasZeroObject.zeroIsTerminal`, and `isZero_terminal` below
records it once — nothing in this repository had written it down before.

## References

* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissage

variable {X : Scheme.{u}}

/-- The terminal object of the category of modules on a scheme is a zero object. This is the
form in which hypothesis (1) of Stacks Tag 01YG names the zero module. -/
theorem isZero_terminal : IsZero (⊤_ X.Modules) :=
  (isZero_zero X.Modules).of_iso
    (terminalIsTerminal.uniqueUpToIso HasZeroObject.zeroIsTerminal)

/-- The terminal module is coherent. -/
theorem isCoherent_terminal : (⊤_ X.Modules).IsCoherent :=
  isCoherent_of_isZero isZero_terminal

variable (P : X.Modules → Prop)

/-- **A property holding on the zero module and stable under extensions of coherent modules is
invariant under isomorphism.** For an isomorphism `e : F ≅ G` the complex `F → G → 0` is short
exact, so stability under extensions carries `P F` and `P 0` to `P G`.

No isomorphism-invariance hypothesis is therefore needed in [Stacks, Tag 01YG], even though the
property there is an arbitrary predicate on modules. -/
theorem property_of_iso (hzero : P (⊤_ X.Modules))
    (hext : ∀ S : ShortComplex X.Modules, S.ShortExact →
      S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent → P S.X₁ → P S.X₃ → P S.X₂)
    {F G : X.Modules} (e : F ≅ G) (hF : F.IsCoherent) (hPF : P F) : P G :=
  have := hF
  hext (ShortComplex.mk e.hom (0 : G ⟶ ⊤_ X.Modules) (by simp))
    (ShortComplex.ShortExact.mk' ((ShortComplex.exact_iff_epi _ rfl).2 inferInstance)
      inferInstance (isZero_terminal.epi _))
    hF (isCoherent_of_iso e.symm) isCoherent_terminal hPF hzero

end DCAG.AlgebraicGeometry.CoherentDevissage

end

end
