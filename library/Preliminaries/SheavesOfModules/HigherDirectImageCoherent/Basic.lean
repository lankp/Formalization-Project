/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HigherDirectImageCoherent/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic

/-!
# Coherence transport, and the degree-zero higher direct image

[Stacks, Tag 02O5] asserts that for a proper morphism `f : X ⟶ S` to a locally Noetherian
scheme and a coherent `𝒪_X`-module `F`, every higher direct image `R ⁱ f_* F` is coherent.
That statement is **not** proved here; see the implementation notes for exactly what blocks it.

What this file provides is the transport layer that the source's proof (and every other
argument about `SheafOfModules.IsCoherent`) needs before it can begin, together with the
degree-zero and negative-degree reductions of the higher direct image:

* coherence and finite type are invariant under isomorphism of sheaves of modules;
* a free sheaf of modules on a finite index type is of finite type;
* a zero sheaf of modules is coherent;
* `R ⁱ f_* F` is coherent for `i < 0`, with no hypothesis on `f` or `F` whatsoever;
* `R ⁰ f_* F` is coherent if and only if `f_* F` is, again with no hypothesis on `f`.

The last item reduces the `i = 0` case of [Stacks, Tag 02O5] to the statement about the
ordinary direct image, so that only the degrees `i > 0` carry genuinely cohomological content.

## Main results

* `DCAG.AlgebraicGeometry.HigherDirectImageCoherent.isFiniteType_of_iso`: finite type is
  invariant under isomorphism, on an arbitrary site.
* `DCAG.AlgebraicGeometry.HigherDirectImageCoherent.isFiniteType_free`: `free I` is of
  finite type for `I` finite.

## Implementation notes

`SheafOfModules.IsCoherent` is, on this branch, declared only for `M : SheafOfModules.{0} R`
with `R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}` and `X : Type`. Consequently every
statement here that mentions coherence is confined to `Scheme.{0}`, and the source's statement
for `Scheme.{u}` cannot even be elaborated: `F.IsCoherent` for `F : X.Modules` with
`X : Scheme.{u}` is an application type mismatch, `X.Modules` having sort `Type (u + 1)` where
`SheafOfModules ?R` of sort `Type 1` is expected. This is a narrowing of the predicate, not of
the mathematics; the universe restriction is recorded explicitly in each statement below rather
than hidden behind a smallness hypothesis.

Beyond that, the mathematical content of [Stacks, Tag 02O5] is still out of reach, but the
inventory of what is missing is narrower than when this file was written. Closure of coherence
under kernels, cokernels and extensions is
`DCAG.SheafOfModules.coherentModules_isWeakSerreClass` in
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/CoherentWeakSerre.lean`, with
locality of coherence
in `library/Preliminaries/ModulesOnSites/Sheaf/CoherenceClosure.lean`; the identification of
coherence with quasi-coherence plus
finite type on a locally Noetherian scheme is
`DCAG.AlgebraicGeometry.CoherentTFAE.isCoherent_iff_isQuasicoherent_and_isFiniteType` in
`library/SchemeTheory/CohomologyOfSchemes/Coherent/NoetherianCoherent.lean`; and coherence over a
ringed space with coherent structure sheaf is Stacks 01BZ,
`DCAG.SheafOfModules.isCoherent_iff_isFinitePresentation`. What remains absent is the
cohomological input: dévissage for coherent sheaves, Chow's lemma, the relative Leray spectral
sequence, and vanishing for relatively ample invertible sheaves. The degree-zero reduction proved
here is what the source's statement gives up without those.

`isFiniteType_of_iso` transports a `SheafOfModules.LocalGeneratorsData` across the restriction
of the isomorphism to each open of the covering, using `SheafOfModules.GeneratingSections.ofEpi`
(packaged as `SheafOfModules.GeneratingSections.equivOfIso`). `isCoherent_of_iso` additionally
transports the kernel condition: postcomposing a map out of a free sheaf with an isomorphism
does not change its kernel, by `CategoryTheory.Limits.kernelCompMono`.

`isZero_over_of_isZero` goes through `SheafOfModules.mapFreeIso` rather than additivity of the
restriction functor: the restriction functor has no `Functor.PreservesZeroMorphisms` instance at
this pin, whereas it does preserve the free sheaf on the empty index type, which is a zero
object.

## References

* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
* [Stacks Project, Tag 01BV](https://stacks.math.columbia.edu/tag/01BV)
* [Stacks Project, Tag 01B4](https://stacks.math.columbia.edu/tag/01B4)
* [Stacks Project, Tag 05U4](https://stacks.math.columbia.edu/tag/05U4)
-/

@[expose] public section

open CategoryTheory SheafOfModules Limits TopologicalSpace
open AlgebraicGeometry

universe u v' u'

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.HigherDirectImageCoherent

/-! ### Transport of finite type along isomorphisms, on an arbitrary site -/

section Site

variable {C : Type u'} [Category.{v'} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [∀ Y : C, HasWeakSheafify (J.over Y) AddCommGrpCat.{u}]
  [∀ Y : C, (J.over Y).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **Finite type is invariant under isomorphism.** A sheaf of modules isomorphic to one of
finite type is of finite type: restrict the isomorphism to each open of a covering by
finite generators and transport the generators along it. -/
theorem isFiniteType_of_iso {M N : SheafOfModules.{u} R} (e : M ≅ N) [N.IsFiniteType] :
    M.IsFiniteType where
  exists_localGeneratorsData := by
    obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData N
    refine ⟨⟨σ.I, σ.X, σ.coversTop, fun i =>
      (GeneratingSections.equivOfIso ((overFunctor R (σ.X i)).mapIso e)).symm
        (σ.generators i)⟩, ⟨fun i => ?_⟩⟩
    have := hσ.isFiniteType i
    dsimp [GeneratingSections.equivOfIso]
    infer_instance

variable [HasWeakSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ Y : C, HasSheafify (J.over Y) AddCommGrpCat.{u}] [HasBinaryProducts C]

/-- **A free sheaf of modules on a finite index type is of finite type.** Its tautological
family of generating sections is indexed by that finite type. -/
instance isFiniteType_free (I : Type u) [Finite I] : (free (R := R) I).IsFiniteType := by
  have : (free.generatingSections (R := R) I).IsFiniteType := ⟨‹Finite I›⟩
  refine ⟨(free.generatingSections (R := R) I).localGeneratorsData, ⟨fun x => ⟨?_⟩⟩⟩
  dsimp [GeneratingSections.localGeneratorsData, GeneratingSections.map]
  infer_instance

end Site

end DCAG.AlgebraicGeometry.HigherDirectImageCoherent

end
