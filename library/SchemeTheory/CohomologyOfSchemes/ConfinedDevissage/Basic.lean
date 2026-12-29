/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConfinedDevissage/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.DevissageNoetherian.Basic

/-!
# Dévissage of coherent modules supported on an irreducible closed subset

[Stacks, Tag 01YH] is the relative form of [Stacks, Tag 01YG]: a property `P` of coherent
modules on a Noetherian scheme `X` holds for every coherent module supported inside a closed
irreducible `Z₀` as soon as

1. in a short exact sequence of coherent modules, any two of the three terms having `P` forces
   the third (two-out-of-three, strictly stronger than 01YG's stability under extensions),
2. `P` holds for `i_* I` whenever `i : Z ⟶ X` is a closed immersion with `Z` integral,
   `Set.range i.base` **strictly** inside `Z₀`, and `I ⊆ 𝒪_Z` quasi-coherent, and
3. there is one coherent `G` with support exactly `Z₀`, generic stalk killed by `𝔪_ξ` and of
   length one over `𝒪_{X,ξ}`, satisfying `P`.

The source's proof has two halves. The first is the Noetherian induction on the support, run
*relative to* `Z₀`; it is proved here, for an arbitrary `P`, from the two steps of
[Stacks, Tag 01YF] taken as hypotheses. The second shows that `P` holds for `i_* I` when
`Set.range i.base` is **all** of `Z₀`; it uses (3) through [Stacks, Tag 01YE] and enters here as
the hypothesis `htop` (see the implementation notes).

The absolute Noetherian induction of
`library/SchemeTheory/CohomologyOfSchemes/DevissageNoetherian/Basic.lean` reduces [Stacks, Tag 01YF]
to
`DCAG.AlgebraicGeometry.DevissageNoetherian.HasSupportSplitting`
([Stacks, Tag 01YD]) and `DCAG.AlgebraicGeometry.DevissageNoetherian.HasIrreducibleDevissage`.
Its quotient class `DCAG.AlgebraicGeometry.DevissageBounded.IsIdealPushforward` puts **no
constraint on where the integral closed subscheme sits**, whereas hypothesis (2) of 01YH is
available only for subschemes inside `Z₀`. So the class is relativized here to
`IsIdealPushforwardIn`, the irreducible step to `HasIrreducibleDevissageIn`, and the induction is
re-run carrying the containment. By `hasIrreducibleDevissage_of_hasIrreducibleDevissageIn` the
relativized step implies the absolute one.

The relativization matches the source: the integral closed subscheme that step 4 of the proof of
[Stacks, Tag 01YF] produces is the *reduced induced structure on the support of the module*, so
its range is the support, which the induction keeps inside `Z₀`.

## Main results

* the relativized irreducible step implies the absolute one:
  `DCAG.AlgebraicGeometry.ConfinedDevissage.hasIrreducibleDevissage_of_hasIrreducibleDevissageIn`
* `DCAG.AlgebraicGeometry.ConfinedDevissage.supp_eq_empty_of_isZero`: a zero module has empty
  support — the converse of
  `DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty`.
* `DCAG.AlgebraicGeometry.ConfinedDevissage.notMem_supp_of_supp_restrict_eq_empty`,
  `DCAG.AlgebraicGeometry.ConfinedDevissage.isZero_restrict_cokernel` and
  `DCAG.AlgebraicGeometry.ConfinedDevissage.notMem_supp_cokernel_of_isIso_restrict`: a morphism
  that restricts to an isomorphism on an open set has a cokernel whose support misses that open
  set.
* `DCAG.AlgebraicGeometry.ConfinedDevissage.supp_cokernel_ssubset_of_isIso_restrict` and
  `DCAG.AlgebraicGeometry.ConfinedDevissage.property_pushforward_of_mono_of_isIso_restrict`: the
  previous step with its hypothesis in the shape [Stacks, Tag 01YE] delivers — an open
  neighbourhood of the generic point on which the inclusion is invertible, rather than a
  statement about the support of the cokernel.

## Implementation notes

**The hypothesis `htop`.** `htop` asks for `P ((i : Z ⟶ X)_* I)` for `Z` integral,
`I ⊆ 𝒪_Z` quasi-coherent and `Set.range i.base = Z₀`. The source obtains it in three steps:

* [Stacks, Tag 01YE] applied to the module `G` of hypothesis (3). It produces `r : ℕ`, a
  coherent ideal `I` on the reduced induced structure of `Z₀`, and a monomorphism
  `i_* (I^{⊕ r}) ⟶ G` that is an isomorphism on a neighbourhood of `ξ`.
* `r = 1`, which is where the length-one condition of hypothesis (3) is used. The generic stalk
  of `i_* (I^{⊕ r})` has length `r` over `𝒪_{X,ξ}` and that of `G` has length `1`, and the two
  agree because the monomorphism is an isomorphism near `ξ`.
* the intersection argument that passes from the single ideal `I` so produced to an arbitrary
  nonzero quasi-coherent ideal `I'`, via `I'' = I ∩ I'` and the two short exact sequences with
  quotients of strictly smaller support. Besides exactness of `i_*` on quasi-coherent
  submodules of the unit, this uses that a **nonzero** quasi-coherent ideal sheaf on an integral
  scheme has full support — i.e. that its stalk at the generic point is the whole residue field
  — which makes the two quotients strictly smaller.

`property_pushforward_of_mono_of_supp_ssubset` and
`property_pushforward_of_mono_of_isIso_restrict` carry out the transfer of `P` from `G` to
`i_* I` once the first two steps have produced a monomorphism with multiplicity one.

**Why the relativized induction is phrased with an arbitrary set `W`.** Neither closedness nor
irreducibility of `W` is used: the induction decreases the support, which is closed because the
module is coherent, and `W` only ever appears in containments. Taking `W = Z₀` gives the
conclusion of 01YH; taking `W = SheafOfModules.supp F` gives `property_of_supp_ssubset`, where
hypothesis (2) supplies the ideals because a subscheme inside a set strictly inside `Z₀` is
strictly inside `Z₀`. Stating the induction once with `W` free lets both uses share it.

The induction itself is the one in
`DCAG.AlgebraicGeometry.DevissageNoetherian.isIdealDevissable_of_isCoherent`, run with `P`
directly in place of the inductive predicate `IsIdealDevissable`: the extra containment
`SheafOfModules.supp M ⊆ W` is carried through the recursion, and it is discharged at each of
the three branches from the fact that every piece the two steps produce has support inside the
support of the module being taken apart.

**The dichotomy that uses hypothesis (2).** A subscheme with range inside `Z₀` has range
either equal to `Z₀` or strictly inside it, so `hproper` and `htop` between them cover every
subscheme the induction meets. This is why
`property_of_irreducible_support_of_topIdeals` needs neither `IsClosed Z₀` nor
`IsIrreducible Z₀` nor the generic point `ξ`: the source uses the irreducibility of `Z₀` only
inside the two halves that are hypotheses here — to know that a closed subset of `Z₀` missing
`ξ` is strictly smaller, and to form the reduced induced structure on `Z₀`.

## References

* [Stacks Project, Tag 01YD](https://stacks.math.columbia.edu/tag/01YD)
* [Stacks Project, Tag 01YE](https://stacks.math.columbia.edu/tag/01YE)
* [Stacks Project, Tag 01YF](https://stacks.math.columbia.edu/tag/01YF)
* [Stacks Project, Tag 01YG](https://stacks.math.columbia.edu/tag/01YG)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits SheafOfModules TopologicalSpace
open DCAG.AlgebraicGeometry.CoherentDevissage
open DCAG.AlgebraicGeometry.DevissageBounded
open DCAG.AlgebraicGeometry.DevissageNoetherian

universe u

namespace DCAG.AlgebraicGeometry.ConfinedDevissage

variable {X : Scheme.{u}}

/-! ### Support and restriction to an open set -/

/-- **A zero module has empty support.** This is the converse of
`DCAG.AlgebraicGeometry.DevissageNoetherian.isZero_of_supp_eq_empty`. Every section of a zero
module vanishes, because the identity morphism is the zero morphism and hence so is the identity
of each module of sections, and every element of a stalk is the germ of a section. -/
theorem supp_eq_empty_of_isZero (M : X.Modules) (h : IsZero M) :
    SheafOfModules.supp M = ∅ := by
  have hid : (𝟙 M : M ⟶ M) = 0 := (IsZero.iff_id_eq_zero M).mp h
  have hsec : ∀ (V : X.Opens) (s : Γ(M, V)), s = 0 := by
    intro V s
    have happ := congrArg (fun φ : M ⟶ M => Scheme.Modules.Hom.app φ V) hid
    simp only [Scheme.Modules.Hom.id_app, Scheme.Modules.Hom.zero_app] at happ
    have hzs := congrArg (fun f : Γ(M, V) ⟶ Γ(M, V) => f.hom s) happ
    simpa using hzs
  ext z
  simp only [Set.mem_empty_iff_false, iff_false]
  rintro ⟨a, ha⟩
  obtain ⟨V, hzV, s, hs⟩ := M.presheaf.exists_germ_eq a
  exact ha (by rw [← hs, hsec V s]; exact map_zero _)

/-- **A point of an open set on which a module restricts to something with empty support is
outside the support of the module.** The comparison is
`AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso`, which identifies the stalk of the
restriction at a point of the open set with the stalk of the module at its image. That
comparison is only an isomorphism of abelian groups, which is exactly the generality
`SheafOfModules.supp` needs, since the support is defined by existence of a nonzero element of
the stalk of the underlying additive presheaf. -/
theorem notMem_supp_of_supp_restrict_eq_empty (C : X.Modules) (U : X.Opens)
    (h : SheafOfModules.supp ((Scheme.Modules.restrictFunctor U.ι).obj C) = ∅)
    (x : X) (hx : x ∈ U) : x ∉ SheafOfModules.supp C := by
  let y : U.toScheme := ⟨x, hx⟩
  let e := (Scheme.Modules.restrictStalkNatIso U.ι y).app C
  rintro ⟨a, ha⟩
  let a' : (Scheme.Modules.toPresheaf X ⋙ TopCat.Presheaf.stalkFunctor Ab.{u} (U.ι y)).obj C := a
  have ha' : a' ≠ 0 := ha
  have key : (ConcreteCategory.hom e.hom) ((ConcreteCategory.hom e.inv) a') = a' := by
    rw [← ConcreteCategory.comp_apply, e.inv_hom_id, ConcreteCategory.id_apply]
  have hb : (ConcreteCategory.hom e.inv) a' ≠ 0 := fun hz => ha' (by rw [← key, hz, map_zero])
  have hmem : y ∈ SheafOfModules.supp ((Scheme.Modules.restrictFunctor U.ι).obj C) :=
    ⟨(ConcreteCategory.hom e.inv) a', hb⟩
  simp [h] at hmem

/-- **The restriction of a cokernel to an open set on which the map is an isomorphism is zero.**
`AlgebraicGeometry.Scheme.Modules.restrictFunctor` is a left adjoint, by
`AlgebraicGeometry.Scheme.Modules.restrictAdjunction`, so it preserves cokernels; an
isomorphism is epi, so its cokernel is zero.

The `PreservesColimitsOfSize` instance has to be produced by hand and at explicit universes:
instance search does not find it, and leaving the universes to elaboration fails to infer
them. -/
theorem isZero_restrict_cokernel {A B : X.Modules} (φ : A ⟶ B) (U : X.Opens)
    (hiso : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)) :
    IsZero ((Scheme.Modules.restrictFunctor U.ι).obj (cokernel φ)) := by
  have hpc : PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor U.ι) :=
    (Scheme.Modules.restrictAdjunction U.ι).leftAdjoint_preservesColimits
  have hep : Epi ((Scheme.Modules.restrictFunctor U.ι).map φ) := inferInstance
  exact IsZero.of_iso (isZero_cokernel_of_epi ((Scheme.Modules.restrictFunctor U.ι).map φ))
    (PreservesCokernel.iso (Scheme.Modules.restrictFunctor U.ι) φ)

/-- A point of an open set on which a morphism restricts to an isomorphism is outside the
support of the cokernel. -/
theorem notMem_supp_cokernel_of_isIso_restrict {A B : X.Modules} (φ : A ⟶ B) (U : X.Opens)
    (hiso : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ)) (x : X) (hx : x ∈ U) :
    x ∉ SheafOfModules.supp (cokernel φ) :=
  notMem_supp_of_supp_restrict_eq_empty _ U
    (supp_eq_empty_of_isZero _ (isZero_restrict_cokernel φ U hiso)) x hx

/-- **The cokernel of a generically invertible morphism is supported strictly inside `Z₀`.** If a
morphism restricts to an isomorphism on a neighbourhood of a point `ξ` of `Z₀`, and the cokernel
is supported inside `Z₀`, then that support is strictly smaller, because it misses `ξ`.

This is the shape in which [Stacks, Tag 01YE] delivers its conclusion — a neighbourhood of the
generic point on which the inclusion is invertible — turned into the hypothesis
`property_of_supp_ssubset` consumes. No irreducibility is used: only that `ξ` lies in `Z₀` and
not in the support. -/
theorem supp_cokernel_ssubset_of_isIso_restrict {A B : X.Modules} (φ : A ⟶ B) {Z₀ : Set X}
    (U : X.Opens) (hiso : IsIso ((Scheme.Modules.restrictFunctor U.ι).map φ))
    (ξ : X) (hξU : ξ ∈ U) (hξ : ξ ∈ Z₀)
    (hsub : SheafOfModules.supp (cokernel φ) ⊆ Z₀) :
    SheafOfModules.supp (cokernel φ) ⊂ Z₀ :=
  lt_of_le_of_ne hsub fun hEq =>
    notMem_supp_cokernel_of_isIso_restrict φ U hiso ξ hξU (hEq.symm.subset hξ)

end DCAG.AlgebraicGeometry.ConfinedDevissage

end

end
