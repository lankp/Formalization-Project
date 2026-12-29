/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundle/SplitQuotientComplementAffineSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Descent.SectionsPullbackComparison.PullbackSection
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.ChowHomologyAndChernClasses.GenuineChern.TwistPullbackIso
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.AffineChartSections
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumExists
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.TautologicalDatumBaseChangeSpec
public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Descent
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.ClassifiesDescent.SectionChain
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.ClassifiesDescent.ExistsClassifies
public import SchemeTheory.Divisors.ProjectiveBundle.ClassifiesDescent.Uniqueness
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalBaseChange
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.PropertiesOfSchemes.Ample.StructureSheaf

/-!
# The complement of the projective bundle of a free quotient is an affine space

Let `X` be a scheme and `0 ⟶ 𝒪_X ⟶ F ⟶ G ⟶ 0` a split short exact sequence of quasi-coherent
modules (`DCAG.RelativeProj.UnitSplitting`: `σ : 𝒪_X ⟶ F`, `u : F ⟶ G`, with retractions
`τ : F ⟶ 𝒪_X`, `σ' : G ⟶ F`), so that `F = G ⊕ 𝒪_X`. Let `i : 𝐏(G) ⟶ 𝐏(F)` be the closed
immersion of `DCAG.RelativeProj.projectiveBundleMapOfEpi u` and `U = 𝐏(F) ∖ i(𝐏(G))` its open
complement (`DCAG.RelativeProj.splitQuotientComplement`). If `G` is free with basis
`e : 𝒪_X^{⊕ ι} ≅ G`, then `U ≅ 𝔸(ι; X)` over `X`
(`DCAG.RelativeProj.UnitSplitting.splitQuotientComplementIso`), the `j`-th coordinate being
`λ(σ'(k_j)) / λ(σ)`, with `k_j = e(e_j)` and `λ : π^*F ⟶ 𝒪(1)` the tautological quotient.

The proof is Yoneda with Tag 01O4. A morphism `f : T ⟶ 𝐏(F)` over `g : T ⟶ X` pulls back a
quotient `q_f : g^*F ⟶ f^*𝒪(1)`; it lands in `U` exactly when `μ_f = q_f ∘ g^*σ` is an isomorphism
(`DCAG.RelativeProj.isIso_pullback_map_hyperplane_iff`), and then `q_f` is, up to `μ_f`, the
quotient `ρ_c = g^*τ + c ∘ g^*u : g^*F ⟶ 𝒪_T` of the morphism
`c = μ_f⁻¹ ∘ q_f ∘ g^*σ' : g^*G ⟶ 𝒪_T`
(`DCAG.RelativeProj.UnitSplitting.overQuotientMap_comp_eq_splitQuotientMap`). Conversely every
`c` is reached, by the morphism classifying `ρ_c`. So morphisms `T ⟶ U` over `X` are the morphisms
`g^*G ⟶ 𝒪_T`, compatibly with pullback in `T`, and for `G` free these are the families
`ι → Γ(T, 𝒪_T)`, which are the morphisms `T ⟶ 𝔸(ι; X)` over `X`
(`AlgebraicGeometry.AffineSpace.homOfVector`).

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 0ERW](https://stacks.math.columbia.edu/tag/0ERW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.RelativeProj

namespace UnitSplitting

variable {X : Scheme.{u}} {F G : X.Modules} {u : F ⟶ G}

/-! ### Morphisms out of the pullback of a free module -/

section Vectors

variable {ι : Type u} (e : SheafOfModules.free (R := X.ringCatSheaf) ι ≅ G)
  {T T' : Scheme.{u}} {g : T ⟶ X}

/-- The presheaf of a module sends every endomorphism of `⊤` to the identity. -/
private theorem presheaf_map_top_apply (M : T.Modules) (a : op (⊤ : T.Opens) ⟶ op (⊤ : T.Opens))
    (t : Γ(M, ⊤)) : M.presheaf.map a t = t := by
  rw [Subsingleton.elim a (𝟙 _), M.presheaf.map_id, ConcreteCategory.id_apply]

/-- The morphism out of `𝒪_T` of a global section `a` sends the unit section to `a`. -/
theorem unitHomEquivTop_app_top_of_eq_one (M : T.Modules) (a : Γ(M, ⊤)) (r : Γ(T, ⊤))
    (hr : r = 1) : (Scheme.Modules.unitHomEquivTop M a).app ⊤ r = a := by
  subst hr
  have h2 : (Scheme.Modules.unitHomEquivTop M a).app ⊤ (1 : Γ(T, ⊤)) =
      (SheafOfModules.unitHomEquiv M (Scheme.Modules.unitHomEquivTop M a)).val (op ⊤) := rfl
  rw [h2, Scheme.Modules.unitHomEquiv_unitHomEquivTop, Scheme.Modules.sectionsTopEquiv_val]
  exact presheaf_map_top_apply M _ _

end Vectors

end UnitSplitting

end DCAG.RelativeProj

end
