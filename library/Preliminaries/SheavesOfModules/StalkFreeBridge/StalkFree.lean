/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFreeBridge/StalkFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.StalkFreeBridge.Comparison
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The stalk of a locally free sheaf of modules on a scheme is free

Mathlib records local freeness of a sheaf of modules through
`SheafOfModules.LocalGeneratorsData.IsLocallyFreeData`, on the slice site, and says nothing
about stalks: `AlgebraicGeometry.Scheme.Modules.restrictStalkNatIso` compares the stalk of a
module with the stalk of its restriction to an open set **only as abelian groups**, with no
semilinearity statement, and there is no identification of the stalk of `SheafOfModules.free I`
with a free module over the stalk of the sheaf of rings.

This file supplies the missing semilinear comparison in the `LocalGeneratorsData` vocabulary.
The mathematics is Stacks Tag 01C9's, already formalized in this repository in its own
`LocallyFreeRank.Trivialization` vocabulary; what is added is the identification of the two
vocabularies (`StalkFreeBridge.Comparison`) and the consequences for a scheme that the slice-site
predicates can actually consume.

## Main results

* `DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv`: generating sections of `M.over U` whose
  structure map is an isomorphism give, at every point `x ∈ U`, an `𝒪_{X,x}`-linear equivalence
  `M_x ≃ₗ (G.I →₀ 𝒪_{X,x})`. This is the semilinear stalk comparison.
* `DCAG.StalkFreeBridge.nonempty_stalkLinearEquiv_of_isLocallyFreeData` is the same statement
  for the `i`-th member of locally free local generators data, and
  `DCAG.StalkFreeBridge.nonempty_stalkBasis_of_isLocallyFreeData` phrases it as a basis of the
  stalk indexed by `(q.generators i).I`.
* `DCAG.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree`: the stalk of a finite
  locally free sheaf is a finite free module over the local ring.

## Implementation notes

**Which `IsFiniteLocallyFree` is consumed.** The repository carries two classes with
character-identical bodies: `AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`
(`library/Preliminaries/SheavesOfModules/LocallyFree.lean`), tagged `@[stacks 01C6 "(2)"]`, and
`DCAG.FiniteLocallyFree.IsFiniteLocallyFree`
(`library/SchemeTheory/PropertiesOfSchemes/FiniteLocallyFree.lean`), untagged. The results here are
stated over the first: it is in a library namespace, it is the one carrying the Stacks attribute
for Tag 01C6, and it is therefore the canonical realization. Since the Tag 05P2
consequences already proved — local freeness, finite type, finite presentation — hang off the
second, `DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree` crosses from the tagged
class to it, so that nothing here needs a third copy. That bridge is a one-liner precisely
because the two classes say the same thing; they should be deduplicated.

**What Tag 05P2 still needs.** The one step missing from
`isFiniteLocallyFree_of_isLocallyFree_of_finite_stalk` is: for `M : X.Modules` with
`M.IsFiniteType`, every stalk `M_x` is a finite `𝒪_{X,x}`-module. The route is available but was
not walked here: `DCAG.SheafOfModules.EpiMono.epi_iff_isLocallySurjective`
(`library/Preliminaries/ModulesOnSites/Sheaf/EpiLocallySurjective.lean`) turns the epimorphism
`(σ.generators j).π` into local surjectivity, and
`TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks` turns that into surjectivity on
stalks; what is then needed is the same slice-site-to-open-subspace transport as in
`StalkFreeBridge.Comparison`, but for generating sections whose structure map is only an
epimorphism, composed with Tag 01C9's `stalk_restrictMod_linearEquiv` and
`stalk_free_linearEquiv` to read the surjection as a surjection `((σ.generators j).I →₀ k) → M_x`
of modules over the *restricted* ring stalk `k`, and finally transported along Tag 01C9's
`restrictStalkRingEquiv`. That is the semilinear bookkeeping of this file done once more for a
non-invertible map.

The implication (1) ⟹ (4) needs the same step and one more thing. Entry (1) — flatness together
with finite presentation — *is* expressible at sheaf level in this repository, as
`AlgebraicGeometry.SheafOfModules.IsFlat` (`library/Preliminaries/ModulesOnSites/Flat.lean`),
and its stalkwise half is already proved: `AlgebraicGeometry.SheafOfModules.isFlat_iff_stalk_flat`
(Tag 05NE) yields `Module.Flat` of the stalk in exactly the spelling used here. The spreading step
is present too, as `DCAG.SheafOfModules.nonempty_over_iso_free_of_stalk_basis` (Tag 0B8J). The
first of the two steps that were missing here, `Module.FinitePresentation` of the stalk from
`M.IsFinitePresentation`, is now `DCAG.StalkFiniteType.finitePresentation_stalk`
(`library/Preliminaries/SheavesOnSpaces/StalkFiniteType/FinitePresentation.lean`), proved
affine-locally
through the tilde construction rather than by the transport sketched above. What remains is the
second, a mismatch at the base ring: Tag 0B8J states its hypothesis over
the `RingCat`-valued stalk `TopCat.Presheaf.stalk X.ringCatSheaf.obj x`, whereas this file and Tag
01C9 work over the `CommRingCat`-valued stalk `X.presheaf.stalk x`. Those are two filtered
colimits taken in different categories and they do not meet. The comparison is
`preservesColimitIso (forget₂ CommRingCat RingCat)`, which Tag 01C9 builds twice — inside
`Trivialization.stalk_restrictRing_ringEquiv` and inside `restrictStalkRingEquiv` — without ever
exposing it as a declaration. Exposing it, and transporting a `Module.Basis` along it, is what
would let the output of this file drive Tag 0B8J.

**The module structure on the stalk.** `Mathlib/Algebra/Category/ModuleCat/Stalk.lean` gives
`Module (R.stalk x) (stalk M.presheaf x)` for a presheaf of modules over a presheaf of
*commutative* rings `R`, but instance search does not fire through the `sheafCompose`-wrapper by
which `X.ringCatSheaf` is built from `X.sheaf`. Tag 01C9 names that instance for its own
spelling (`LocallyFreeRank.instModuleStalkF`); `AlgebraicGeometry.Scheme.Modules.moduleStalk`
names it at the `AlgebraicGeometry.Scheme.Modules` spelling, which is the one a consumer on a
scheme has.

## References

* [Stacks Project, Tag 05P2](https://stacks.math.columbia.edu/tag/05P2)
* [Stacks Project, Tag 01C9](https://stacks.math.columbia.edu/tag/01C9)
* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace

universe w u

namespace DCAG.StalkFreeBridge

variable {X : Scheme.{u}}

/-- Every point of the space lies in some member of an open covering family. -/
private theorem exists_mem_of_coversTop {T : Type u} [TopologicalSpace T] {ι : Type w}
    (U : ι → Opens T) (hU : (Opens.grothendieckTopology T).CoversTop U) (x : T) :
    ∃ i, x ∈ U i :=
  ((Opens.coversTop_iff T U).1 hU).exists_mem x

/-- **The semilinear stalk comparison.** A family of generating sections of `M.over U` whose
structure map `free G.I ⟶ M.over U` is an isomorphism exhibits, at every point `x` of `U`, the
stalk `M_x` as the free `𝒪_{X,x}`-module on `G.I`.

This is the statement Mathlib lacks: its `Scheme.Modules.restrictStalkNatIso` compares the two
stalks only as abelian groups. The proof is Stacks Tag 01C9's
`LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp`, reached through
`DCAG.StalkFreeBridge.trivializationOfGeneratingSections`. -/
theorem nonempty_stalkLinearEquiv (U : X.Opens) (M : X.Modules)
    (G : (M.over U).GeneratingSections) [IsIso G.π] {x : X} (hx : x ∈ U) :
    Nonempty (ToType (TopCat.Presheaf.stalk M.val.presheaf x)
      ≃ₗ[ToType (X.presheaf.stalk x)] (G.I →₀ ToType (X.presheaf.stalk x))) :=
  LocallyFreeRank.Trivialization.stalk_linearEquiv_finsupp (X : TopCat.{u}) X.sheaf M x hx
    (trivializationOfGeneratingSections U M G)

/-- The semilinear stalk comparison for the `i`-th member of locally free local generators data:
at a point of `q.X i`, the stalk of `M` is the free `𝒪_{X,x}`-module on `(q.generators i).I`. -/
theorem nonempty_stalkLinearEquiv_of_isLocallyFreeData (M : X.Modules)
    (q : SheafOfModules.LocalGeneratorsData.{w} M) [hq : q.IsLocallyFreeData] (i : q.I)
    {x : X} (hx : x ∈ q.X i) :
    Nonempty (ToType (TopCat.Presheaf.stalk M.val.presheaf x)
      ≃ₗ[ToType (X.presheaf.stalk x)] ((q.generators i).I →₀ ToType (X.presheaf.stalk x))) :=
  have := hq.isIso i
  nonempty_stalkLinearEquiv (q.X i) M (q.generators i) hx

/-- The same, read as a basis of the stalk indexed by the local generators. -/
theorem nonempty_stalkBasis_of_isLocallyFreeData (M : X.Modules)
    (q : SheafOfModules.LocalGeneratorsData.{w} M) [q.IsLocallyFreeData] (i : q.I)
    {x : X} (hx : x ∈ q.X i) :
    Nonempty (Module.Basis (q.generators i).I (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :=
  (nonempty_stalkLinearEquiv_of_isLocallyFreeData M q i hx).elim
    fun e ↦ ⟨Module.Basis.ofRepr e⟩

/-- The stalk of a finite locally free sheaf of modules is a free module of finite rank over the
local ring. Stated over the tagged class
`AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree`; see the implementation notes. -/
theorem freeAndFinite_stalk_of_isFiniteLocallyFree (M : X.Modules)
    [hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) M] (x : X) :
    Module.Free (ToType (X.presheaf.stalk x))
        (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) ∧
      Module.Finite (ToType (X.presheaf.stalk x))
        (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) := by
  obtain ⟨q, hq, hqf⟩ := hM.exists_isFiniteLocallyFreeData
  have := hq
  obtain ⟨i, hi⟩ := exists_mem_of_coversTop q.X q.coversTop x
  obtain ⟨b⟩ := nonempty_stalkBasis_of_isLocallyFreeData M q i hi
  have : Finite (q.generators i).I := (hqf.isFiniteType i).finite
  exact ⟨Module.Free.of_basis b, Module.Finite.of_basis b⟩

/-- The two copies of finite local freeness carried by the repository agree. This crosses from
the tagged library class to `DCAG.FiniteLocallyFree.IsFiniteLocallyFree`, off which the Tag
05P2 consequences already proved hang; it is a one-liner because the two classes have identical
bodies, and it exists so that nothing here needs a third copy. -/
theorem finiteLocallyFree_isFiniteLocallyFree (M : X.Modules)
    [hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) M] :
    DCAG.FiniteLocallyFree.IsFiniteLocallyFree (R := X.ringCatSheaf) M := by
  constructor
  exact hM.exists_isFiniteLocallyFreeData

/-- The converse of `finiteLocallyFree_isFiniteLocallyFree`. -/
theorem isFiniteLocallyFree_of_finiteLocallyFree (M : X.Modules)
    [hM : DCAG.FiniteLocallyFree.IsFiniteLocallyFree (R := X.ringCatSheaf) M] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree (R := X.ringCatSheaf) M := by
  constructor
  exact hM.exists_isFiniteLocallyFreeData

end DCAG.StalkFreeBridge

end
