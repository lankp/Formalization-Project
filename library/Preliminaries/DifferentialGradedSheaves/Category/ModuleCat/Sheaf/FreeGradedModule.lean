/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FreeGradedModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Preliminaries.ModulesOnSites.Sheaf.UngradedAlgebras
public import Preliminaries.Tags.StacksAttribute

/-!
# The free graded module on a sheaf of graded sets

Let `R` be a sheaf of rings on a site and let `A` be a sheaf of `ℤ`-graded `R`-algebras. A
*sheaf of graded sets* is a sheaf of sets `S` together with a morphism `deg : S ⟶ underline ℤ`
to the constant sheaf of integers. The *free graded `A`-module* `A[S]` on `S` has, in total
degree `n`, the sheafification of the presheaf

`U ↦ ⨁_{s ∈ S(U), deg s = i} s · A^{n - i}(U)`

and it is characterized by having one homogeneous generator of degree `n` for every local
section of `S` of degree `n`.

This file builds that presentation, its sheafification, the graded `A`-module structure on the
result, the canonical generators, and the universal property: a family of homogeneous
generators in an arbitrary graded `A`-module extends uniquely to a homomorphism out of `A[S]`.

## Main definitions

* `DCAG.SheafOfGradedSets` is a sheaf of graded sets on a site, and
  `DCAG.SheafOfGradedSets.HasDegree S U s n` says that the local section `s` has degree `n`,
  i.e. that its degree is the image of the constant integer `n` in the constant sheaf.
* `DCAG.SheafOfGradedSets.Index S U` is the index set of the presentation: pairs of an
  integer `i` and a local section of degree `i`.
* `SheafOfModules.freePiece A S n` is the sheafification of `freePres A S n`, and
  `SheafOfModules.freeUnit A S n` the canonical morphism to it.
* `SheafOfModules.presAct` and `SheafOfModules.freeActBilin` are the action of a homogeneous
  section of `A` on the presentation and on its sheafification.
* `SheafOfModules.freeGradedModule A S` is the free graded `A`-module `A[S]`, and
  `SheafOfModules.freeGenerator` its family of canonical generators.
* `SheafOfModules.GradedGeneratorFamily S M` is a restriction-compatible family of homogeneous
  sections of a graded module indexed by a sheaf of graded sets.
* `SheafOfModules.liftHom` is the homomorphism out of `A[S]` determined by such a family.
* `SheafOfModules.dPres` is the differential of the presentation when `A` carries a
  differential: the generators are closed, so the Leibniz rule forces
  `d (s · a) = (-1)^{deg s} s · d a`, and `SheafOfModules.dPresHom` is it as a morphism of
  presheaves of modules.
* `SheafOfModules.freeD` is the differential of `A[S]`, the unique extension of `dPres` to the
  sheafification, `SheafOfModules.freeComplex` the resulting cochain complex and
  `SheafOfModules.freeDGModule` the free differential graded `D`-module `D[S]`.
* `SheafOfModules.postcompBilin` post-composes a bilinear map of presheaves of modules with a
  morphism out of its target, and `SheafOfModules.GradedModule.app_castHom`,
  `SheafOfModules.GradedModule.smul_sectionRestrict`,
  `SheafOfModules.GradedAlgebra.mul_castHom_left` are the transport lemmas the degree
  bookkeeping needs.

## Main results

* `SheafOfModules.freeActBilin_one` and `SheafOfModules.freeActBilin_assoc` are the unit and
  associativity laws of the action, so that `freeGradedModule A S` is a graded `A`-module.
* `SheafOfModules.freeGeneratorSection_eq` and `SheafOfModules.freeUnit_freeOf` identify the
  generators inside the presentation and show that every summand `s · a` of the presentation is
  the generator of `s` acted on by `a`.
* `SheafOfModules.freeActBilin_generator` computes the action of `A` on a generator.
* `SheafOfModules.freeD_freeD` and `SheafOfModules.freeD_freeActBilin` are the square-zero law
  and the Leibniz rule of the differential of `A[S]`, and
  `SheafOfModules.freeD_freeGeneratorSection` says every canonical generator is closed, which
  is what pins the differential down.
* `SheafOfModules.forgetToGradedModule_freeDGModule` says the graded module underlying `D[S]`
  **is** `A[S]`, where `A` is the graded algebra underlying `D` — the pieces and the action
  agree on the nose, not merely up to isomorphism. Its two halves are
  `SheafOfModules.freeDGModule_piece` and `SheafOfModules.freeDGModule_mul_app`.

## Implementation notes

The base is an arbitrary sheaf of rings `R` on an arbitrary site rather than the structure
sheaf of a ringed site, and the universes of the site, the ring, the pieces of the algebra and
the values of the sheaf of graded sets are independent. The module universe of `A[S]` is
**forced**, not chosen: the sections of the presentation are a direct sum indexed by a type in
`Type w` with summands in `Type a`, so they live in `Type (max w a)` and nowhere smaller. No
universe is specialized anywhere below.

The action of `A` on the sheafification is obtained from the action on the presentation by
`DCAG.BilinearMap.extend`: a bilinear map into a *sheaf* extends uniquely along a locally
bijective morphism, and `PresheafOfModules.toSheafify` is locally bijective. This is why the
file needs `HasWeakSheafify J AddCommGrpCat` and `J.WEqualsLocallyBijective AddCommGrpCat` at
the module universe, and nothing more: no abelian structure on `SheafOfModules R`, and no
colimits of sheaves of modules. These are exactly the hypotheses under which
`PresheafOfModules.sheafification` exists. Sheafifying the action one variable at a time, rather
than through a tensor product, also keeps the three module universes independent.

Every law of the graded module whose two sides live in propositionally but not definitionally
equal degrees is stated with `HEq`, and proved by transporting along `SheafOfModules.castHom` —
for the presentation, along the companion `SheafOfModules.freeCast`. The two are related by
`SheafOfModules.castHom_freeUnit`.

The presentation is built once, for an arbitrary family of coefficients
`X : ℤ → SheafOfModules R`, and `freeSections`, `freePres` and `freePiece` are that construction
at `X = A.piece`: nothing but the degreewise pieces of `A` enters the presentation, so the
generality is free, and it is the form in which a graded `A`-module `N` appears as the
coefficients of `N[S]`. `coeffSections` and `coeffOf` are `abbrev`s, so the two layers unfold
into one another and the free module's lemmas are the general ones applied at `A.piece`. No
action is constructed at the general level: a graded sheaf of modules carries none, and the
action of `A` on `A[S]` is the content of the rest of this file.

Two shapes of the same type recur and must be kept apart in *statements*: the sections of the
presentation are `freeSections A S n U` when written as a direct sum and
`↑((freePres A S n).obj U)` when written as sections of a presheaf of modules. They are
definitionally equal, so term-mode proofs never notice, but `rw` does: a goal mixing the two is
not type-correct at `implicit` transparency and `kabstract` refuses it. Accordingly the lemmas
that are rewritten with at the level of the presentation use the direct-sum spelling, the ones
rewritten with after sheafification use the presheaf spelling, and the proofs that cross the
boundary are written as `calc` chains of `Eq.trans` and `congrArg`. For the same reason
restriction maps appear as `DCAG.sectionRestrict`, whose target type is written plainly,
rather than as `PresheafOfModules.map`, whose target is a restriction of scalars.

The differential is built in two stages. On the presentation, `dPres` is square-zero,
`R`-linear, compatible with restriction and satisfies the Leibniz rule; the signs come from
`Int.negOnePow_add` over `j + (n - j) = n`, which is exactly the statement that the sign of a
generator and the sign of its coefficient multiply to the sign of the total degree. On the
sheafification, `freeD` is obtained from `dPres` through `PresheafOfModules.sheafifyHomEquiv'`
rather than by sheafifying a morphism functorially, so that `freeD_unit` — the identity
`freeD (freeUnit ζ) = freeUnit (dPres ζ)` — is available as the one computation rule; both the
square-zero law and the Leibniz rule are then transported across it, the former by
`freePiece_hom_ext` and the latter by `DCAG.eq_of_forall_lift` on local lifts, in the same
pattern as `freeActBilin_one` and `freeActBilin_assoc`.

The differential graded module is stated for `A = D.toGradedAlgebra` rather than for a graded
algebra `A` together with a proof `D.toGradedAlgebra = A`: the type
`DifferentialGradedModule D` does not mention `A` at all, so nothing is lost, and a consumer
holding such a proof obtains the general form by `subst`.

`FreeGradedModuleData` is a bundle because that is the shape of the source's statement: the free
graded module is characterized by the conjunction of all of these properties, and no proper subset
of them is the content of Tag 0FSF. Its individual fields are the named results above. The two
spellings of the presentation's sections — `freeSections A S n U` as a direct sum and
`(presentation n).obj U` as sections of a presheaf of modules — are related in the bundle by
`presentation_obj`, which for the free module built here is the identity `LinearEquiv.refl`;
likewise `piece_iso` is `Iso.refl`. Those two fields are therefore not slack in the statement: they
are what lets a *different* construction of the free module satisfy it.

## References

* [Stacks Project, Tag 0FSF](https://stacks.math.columbia.edu/tag/0FSF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FQZ](https://stacks.math.columbia.edu/tag/0FQZ)
-/
@[expose] public section

open CategoryTheory CategoryTheory.Limits DirectSum

universe w t a v u w₁ w₂ w₃

namespace SheafOfModules

open DCAG
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- Transport along an equality of degrees commutes with a homomorphism of graded modules. -/
theorem GradedModule.app_castHom {A' : GradedAlgebra.{t, a} R}
    {M N : GradedModule.{t, a, w₁} A'} (φ : GradedModule.Hom M N) {k k' : ℤ} (h : k = k')
    (U : Cᵒᵖ) (x : (M.piece k).val.obj U) :
    (φ.app k').val.app U (castHom M.piece h U x) =
      castHom N.piece h U ((φ.app k).val.app U x) := by
  subst h; rfl

end SheafOfModules
