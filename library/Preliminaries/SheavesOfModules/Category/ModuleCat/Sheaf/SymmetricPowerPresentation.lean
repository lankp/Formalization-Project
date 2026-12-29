/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricPowerPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricStalkSheaf
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import Preliminaries.Tags.StacksAttribute

/-!
# Presenting the symmetric powers of a sheaf of modules on a space

Let `X` be a topological space, `O♯` a sheaf of commutative rings on it and
`M₂ --q--> M₁ --p--> M ⟶ 0` a presentation of sheaves of `O♯`-modules. Stacks Tag 01CJ asserts
that in every degree `n ≥ 1` the sequence

`M₂ ⊗ Sym^{n-1}(M₁) ⟶ Symⁿ(M₁) ⟶ Symⁿ(M) ⟶ 0`

is exact, and the proof the source gives is a single citation to the module-level Tag 00DO. This
file carries out the transport of 00DO across the stalk, for the symmetric half of the tag:

* the stalk of `Symⁿ(M₁)` is identified with `Symⁿ` of the stalk, and the identification is
  computed on the germ of a product of degree-one generators. This is Tag 01CH, already on this
  branch as `SheafOfModules.symmetricPowerStalkEquiv` and
  `SheafOfModules.symmetricPowerStalkEquiv_germ_homogeneousProd`, and is reused rather than
  rebuilt;
* under that identification the second map of the sequence *is* `Symⁿ(pₓ)`
  (`symmetricPowerStalkEquiv_symDesc`);
* hence the second map is an **epimorphism** (`epi_symDesc_app`), which is the clause
  `⟶ 0` of the source's sequence, and its kernel on each stalk is the image of
  `m ⊗ y ↦ qₓ(m)·y` (`stalkMapL_symDesc_eq_zero_iff`), which is the kernel half of the
  source's exactness assertion.

## Main definitions

* `SheafOfModules.SymPresentation.valHom`: a morphism of sheaves of modules read as one of the
  underlying presheaves of modules over the presheaf of commutative rings — the shape
  `PresheafOfModules.stalkMapL` consumes.

## Main results

* `SheafOfModules.SymPresentation.epi_iff_surjective_stalkMapL`: epimorphy of a morphism of
  sheaves of modules on a space is surjectivity of its stalk maps, in the `CommRingCat`-linear
  spelling. This is `AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap` with the
  stalk map respelled; `stalkMap_apply` proves the two underlying functions agree by `rfl`.

## Implementation notes

**What of Tag 01CJ is here and what is elsewhere.** The tag is the conjunction of two clauses:
the second map is surjective, and the sequence is exact at the middle term. The first is proved
here (`epi_symDesc_app`) and carries the tag with a clause comment. The second is proved in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricPresentationExact`, as
`SheafOfModules.SymPresentation.symmetricPresentation_exact`, which carries the tag too; the
covering set for the symmetric half of Tag 01CJ is that pair. Neither subsumes the other:
`epi_symDesc_app` holds in every degree and needs no exactness hypothesis, while
`symmetricPresentation_exact` states the sequence of the source.

What this file contributes to the exactness clause is the identification of the *kernel* of the
second map on every stalk with the submodule `im(m ⊗ y ↦ qₓ(m)·y)` of `Sym^{k+1}(M₁ₓ)`
(`stalkMapL_symDesc_eq_zero_iff`), which together with the fact that exactness of a short complex
of sheaves of modules on a space is a stalkwise condition
(`AlgebraicGeometry.SheafOfModules.exact_iff_stalkFunctor_map_exact`) reduces the clause to the
matching identification of the *image* of the first map
`SheafOfModules.GradedAlgebra.generatorMul`. That last step needs the stalk of the sheafified
tensor product `M₂ ⊗ Sym^k(M₁)` and the compatibility of the multiplication
`A_1 ⊗ A_k ⟶ A_{1+k}` with the product of the symmetric algebra of the stalk, and is what
`SymmetricPresentationExact` supplies.

The stalk comparison it uses is `PresheafOfModules.tensorSheafStalkEquiv`, with its germ formula
`PresheafOfModules.tensorSheafStalkEquiv_tensorSheafGerm`, in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorBifunctorStalk`. That comparison was,
when
this file was written, available only for the bespoke tensor product of
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace`
  (`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorStalkIso`) and not for
`DCAG.SheafOfModules.Tensor.sheafTensor`, which is the tensor product the complex of
`PowerPresentationSequences` is built from; it turned out to be a *transport* rather than a
construction, since the two tensor products are the same one, with
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf =
DCAG.SheafOfModules.Tensor.sheafTensor`
  holding by `rfl`.

The compatibility of `A.mul 1 k` with the product of the symmetric algebra of the stalk, together
with the `1 + k` versus `(k+1 : ℕ)` reindexing, is the remaining content, and it is where the work
was. Note `symmetricPowerStalkEquiv` is pinned down only on products of degree-one generators, so
that compatibility is proved on a germ tensored with a product of degree-one germs and extended by
`SymPow.ext_of_prod_ι`.

**The exterior half of Tag 01CJ is not here, and is no longer open.** It is the same argument,
transcribed in `Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPresentationExact`
as
`SheafOfModules.ExtPresentation.epi_extDesc_app` and
`SheafOfModules.ExtPresentation.exteriorPresentation_exact`. Several declarations of this file
were reused there verbatim rather than restated, because they mention no symmetry:
`SheafOfModules.SymPresentation.valHom`, `epi_iff_surjective_stalkMapL` and
`exists_common_germ`. The exterior-specific inputs are the exterior Tag 01CG
(`SheafOfModules.extPowCmp_eq_sheafifyUnit_comp`, in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerComparison`), the exterior Tag
01CH
(`PresheafOfModules.extPowStalkEquiv` with `PresheafOfModules.extPowStalkL_germ_ιMulti`, in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk`, bundled for a sheaf of
graded
algebras as `SheafOfModules.exteriorPowerStalkEquiv` in
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorStalkUngraded`),
`exterior_power_presentation` in place of `symmetric_power_presentation`, and
`ExteriorAlgebra.powExtₛₗ` in place of `SymPow.ext_of_prod_ι`.

**Two spellings of the stalk of the sheaf of rings.** `AlgebraicGeometry.SheafOfModules.stalkMap`
records linearity over the `RingCat`-valued stalk of the sheaf of rings, while
`PresheafOfModules.symPowStalkEquiv` and `PresheafOfModules.stalkMapL` record it over the
`CommRingCat`-valued stalk of the sheaf of commutative rings — the only one of the two carrying a
`CommRing` instance, hence the only one over which `SymmetricAlgebra` and `SymPow.symmetricPower`
can be formed. The two stalks are different types; the two module structures are on the same
abelian group and the two stalk maps are the same function, which `stalkMap_apply` proves by
`rfl`, so the crossing is confined to that lemma and to `epi_iff_surjective_stalkMapL`.

**The degree is always a variable.** No statement below writes a numeral degree. `A.piece (n : ℤ)`
for a variable `n` is opaque, but `SymPow.symmetricPower` sits over the reducible
`SymmetricAlgebra`, a `RingCon` quotient of `TensorAlgebra`, and with a numeral degree `whnf`
unfolds `symmetricPower (1 + 1)` through `Submodule.mul` and `Submodule.span` into that quotient,
which exhausts the heartbeat limit while elaborating the *statement*. The degree-`k+1` statements
of the last section keep `k` a variable.

**`rw` is avoided in favour of `congrArg` and `Eq.trans`.** Every proof below that touches
`symmetricPowerStalkEquiv` is written as a chain of `congrArg`/`Eq.trans` rather than with `rw` or
`simp`. The terms involved contain the stalk colimit and the symmetric-algebra quotient, and
`kabstract` — which `rw` uses to build its motive, and which calls `whnf` on subterms — exhausts
the heartbeat limit on them; the same goes for `rcases` on an existential when the goal is one of
these equations, which is why `exists_common_germ` is eliminated with `Exists.elim` and not with
`obtain`.

**Universes.** The single universe `u` carries the space, the sheaf of rings and the modules, and
the ring universe and the module universe of the graded algebras are equal. Both are inherited,
not chosen: Mathlib's module structure on the stalk of a presheaf of modules
(`Mathlib/Algebra/Category/ModuleCat/Stalk.lean`) exists only for `X : TopCat.{u}`,
`R : X.Presheaf CommRingCat.{u}` and modules in `u`, and
`SheafOfModules.symmetricPower_isSheafification` is stated for `GradedAlgebra.{w, w}`. Tag 01CJ is
stated in the equal-universe case, so nothing the source says is narrowed.

**The namespace.** Everything below lives in `SheafOfModules.SymPresentation` rather than in
`SheafOfModules`, so that the generic names `valHom` and `exists_common_germ` cannot collide with
a declaration of the same name elsewhere in the library. The stalk identification itself is taken
from `Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SymmetricStalkSheaf`, which carries
Tag 01CH
for the symmetric powers; nothing of it is rebuilt here.

## References

* [Stacks Project, Tag 01CJ](https://stacks.math.columbia.edu/tag/01CJ)
* [Stacks Project, Tag 00DO](https://stacks.math.columbia.edu/tag/00DO)
* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 01CH](https://stacks.math.columbia.edu/tag/01CH)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace CategoryTheory.Sheaf

universe u

namespace SheafOfModules.SymPresentation

variable {X : TopCat.{u}} {Osharp : Sheaf (Opens.grothendieckTopology ↥X) CommRingCat.{u}}

/-! ### Stalk maps, and germs of a finite family of stalk elements -/

variable {N₁ N₂ : SheafOfModules.{u} (toRingCat (Opens.grothendieckTopology ↥X) Osharp)}

/-- A morphism of sheaves of modules, read as a morphism of the underlying presheaves of modules
over the presheaf of commutative rings. This is the shape
`PresheafOfModules.stalkMapL` consumes. -/
noncomputable abbrev valHom (f : N₁ ⟶ N₂) :
    (PresheafOfModules.restrictScalars
        (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))).obj N₁.val ⟶
      (PresheafOfModules.restrictScalars
        (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))).obj N₂.val :=
  (PresheafOfModules.restrictScalars
    (toRingCatMap (Opens.grothendieckTopology ↥X) (𝟙 Osharp.obj))).map
      ((SheafOfModules.forget (toRingCat (Opens.grothendieckTopology ↥X) Osharp)).map f)

/-- **Epimorphy of a morphism of sheaves of modules on a space is surjectivity of its stalk
maps**, with the stalk map in the `CommRingCat`-linear spelling of `stalkMapL`. -/
theorem epi_iff_surjective_stalkMapL (f : N₁ ⟶ N₂) :
    Epi f ↔ ∀ x : ↥X, Function.Surjective (PresheafOfModules.stalkMapL x (valHom f)) :=
  (AlgebraicGeometry.SheafOfModules.epi_iff_surjective_stalkMap f).trans
    (forall_congr' fun x => by
      exact ⟨fun h t => by obtain ⟨w, hw⟩ := h t; exact ⟨w, hw⟩,
        fun h t => by obtain ⟨w, hw⟩ := h t; exact ⟨w, hw⟩⟩)

/-- A finite family of germs at `x` is represented by sections over a single open neighbourhood
of `x`: the intersection of neighbourhoods on which each is defined. -/
theorem exists_common_germ (P : TopCat.Presheaf AddCommGrpCat.{u} X) (x : ↥X) (n : ℕ)
    (m : Fin n → ↑(TopCat.Presheaf.stalk P x)) :
    ∃ (U : Opens ↥X) (hx : x ∈ U) (s : Fin n → P.obj (op U)),
      ∀ i, TopCat.Presheaf.germ P U x hx (s i) = m i := by
  choose U hU t ht using fun i : Fin n => TopCat.Presheaf.exists_germ_eq P (m i)
  have hW : x ∈ (⨅ i, U i : Opens ↥X) := by
    have h : x ∈ (↑(⨅ i, U i) : Set ↥X) := by
      rw [Opens.coe_iInf]
      exact Set.mem_iInter.2 hU
    exact h
  refine ⟨⨅ i, U i, hW, fun i => P.map (homOfLE (iInf_le U i)).op (t i), fun i => ?_⟩
  exact (TopCat.Presheaf.germ_res_apply P (homOfLE (iInf_le U i)) x hW (t i)).trans (ht i)

end SheafOfModules.SymPresentation

end
