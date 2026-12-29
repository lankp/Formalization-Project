/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EnriquesSeveriZariski/Multiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleTheory.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.PropertiesOfSchemes.InvertibleStalkFree
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafWorldBridge
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.Divisors.DivisorInvertibleSheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleTrivialization

/-!
# Multiplication by a global section of a tensor power

Let `X` be a scheme, `L` an invertible `𝒪_X`-module, `σ` a global section of the tensor power
`L ^⊗ e` for some `e : ℕ`, and `F` an arbitrary `𝒪_X`-module. Multiplication by `σ` is a
morphism of `𝒪_X`-modules

`F ⊗ L ^⊗ n ⟶ F ⊗ L ^⊗ (n + e)`,

one for every integer `n`. This file builds that morphism and computes it on the stalk at a
point, which is where the two facts an Enriques--Severi--Zariski argument needs come from:

* at a point of the nonvanishing open `X_σ` the stalk map is **bijective**, in particular
  injective -- `σ` trivialises `L ^⊗ e` there, and tensoring a bijection of stalks with `F_y`
  keeps it bijective;
* at a point off `X_σ` the **whole image** of the stalk map lies in `𝔪_y · (F ⊗ L ^⊗ (n+e))_y`
  -- the germ of `σ` lies in `𝔪_y · (L ^⊗ e)_y` by the definition of vanishing, and an
  elementary tensor whose second factor lies in `I · ⊤` lies in `I · ⊤`.

## The construction

`mulSection` is `F` tensored on the left with `mulSectionPow`, and `mulSectionPow` is the
composite the source describes,

`L ^⊗ n ≅ L ^⊗ n ⊗ 𝒪_X --(1 ⊗ σ)--> L ^⊗ n ⊗ L ^⊗ e ≅ L ^⊗ (n + e)`,

in which `σ` is read as the morphism `𝒪_X ⟶ L ^⊗ e` it induces
(`AlgebraicGeometry.SheafOfModules.unitHomEquiv`), the first isomorphism is the right unit
constraint of the tensor product of sheaves of modules
(`DCAG.SheafOfModules.Invertible.tensorProductRightUnitor`) and the last is the addition law
for the tensor powers of Stacks Tag 01CU (`DCAG.Ample.tensorPowModuleAddIso`). Neither
structural isomorphism is ever evaluated: only the fact that each is an isomorphism is used, and
that enters through `bijective_stalkLinearMap_of_inverse` and through linearity of a stalk map.

## Main results

* `DCAG.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus`: a global section of
  an invertible module is a stalk basis at every point of its nonvanishing locus.

## Implementation notes

**Which way the morphism is tensored.** `AlgebraicGeometry.Scheme.Modules.tensorRightMap` and
its stalk naturality `AlgebraicGeometry.tensorStalkEquiv_tensorRightMap` tensor a morphism on
the left of a fixed module, `A ⊗ G ⟶ B ⊗ G`; the twist `F ⊗ L ^⊗ n` keeps `F` fixed and moves
the *second* factor, so what is needed is the mirror image. That is
`AlgebraicGeometry.Scheme.Modules.tensorLeftMap`, in
`StacksFrontier/AlgebraicGeometry/Divisors/TensorCanonicalSection.lean`, and it is imported here;
what this file adds is its stalk naturality, the mirror of the existing proof. The braiding is
not used, so no formula for it is needed.

**Isomorphisms are consumed as pairs of mutually inverse morphisms, not through `IsIso`.** The
structural isomorphisms above are stated at the `SheafOfModules (structureSheaf X.presheaf _)`
spelling of `X.Modules`, which is `X.Modules` by `rfl` but is a syntactically different
category instance, and `CategoryTheory.Iso.isIso_hom` is therefore not *found* for them by
instance search: it fails with `failed to synthesize IsIso ...`. So
`AlgebraicGeometry.bijective_stalkLinearMap`, which takes `[IsIso f]`, cannot be used, and
`bijective_stalkLinearMap_of_inverse` takes `hom_inv_id` and `inv_hom_id` as plain hypotheses
instead; those are accepted across the spelling gap by `exact`, which checks at default
transparency.

**The source of `sectionHom` is the stalk that had to be identified.** The stalk map of
`𝒪_X ⟶ M` goes out of the stalk of `𝒪_X` *as a module over itself*, a colimit in `Ab`, whereas
"multiplication by the germ of `σ`" is indexed by the stalk `𝒪_{X,y}`, a colimit in
`CommRingCat`. `DCAG.Ample.unitStalkEquiv` is the comparison, and
`stalkLinearMap_sectionHom` is the only place it is needed: with it, bijectivity of the stalk
map of `sectionHom` is exactly the stalk-basis property of the germ of `σ`.

## References

* [Stacks Project, Tag 0FD7](https://stacks.math.columbia.edu/tag/0FD7)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

open scoped TensorProduct

universe u

namespace DCAG.EnriquesSeveriZariski

/-! ### Tensor products of linear maps -/

variable {X : Scheme.{u}}

/-! ### Multiplication by a global section -/

/-- **A global section of an invertible module is a stalk basis at every point of its
nonvanishing locus.** Pick any stalk basis `b` at `y`; the germ of `σ` is `r • b` for a unique
`r`, and not vanishing at `y` forces `r` to be a unit by
`DCAG.ModuleStalk.smul_mem_maximalSmul_iff`, so `r • b` is again a stalk basis. -/
theorem isStalkBasis_Γgerm_of_mem_nonvanishingLocus (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (σ : Γ(M, ⊤)) {y : X}
    (hy : y ∈ DCAG.Ample.nonvanishingLocus M σ) :
    DCAG.Divisors.IsStalkBasis M y ((M.presheaf.Γgerm y).hom σ) := by
  obtain ⟨V, hyV, b, hb⟩ := DCAG.InvertibleStalk.exists_germ_isStalkBasis M y
  have hco := hb.smul_coord ((M.presheaf.Γgerm y).hom σ)
  rw [DCAG.Ample.mem_nonvanishingLocus_iff, ← hco] at hy
  rw [← hco]
  have h := (DCAG.ModuleStalk.smul_mem_maximalSmul_iff
    (hb.coord ((M.presheaf.Γgerm y).hom σ)) _).not.mp hy
  rw [not_or, not_not] at h
  exact hb.smul_of_isUnit h.1

end DCAG.EnriquesSeveriZariski

end
