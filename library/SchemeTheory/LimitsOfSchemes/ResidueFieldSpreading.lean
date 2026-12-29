/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ResidueFieldSpreading.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.RingTheory.Localization.Away.Basic
public import SchemeTheory.LimitsOfSchemes.CanonicalAffine
public import SchemeTheory.LimitsOfSchemes.PullbackCanonical
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.Descent.QuasiCoherent.ZariskiGluing
public import SchemeTheory.LimitsOfSchemes.CanonicalDescent
public import SchemeTheory.LimitsOfSchemes.AffineFaithful
public import SchemeTheory.LimitsOfSchemes.Descend
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.WithAlgebraicStructures
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationCokernel
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import SchemeTheory.PropertiesOfSchemes.Category.ModuleCat.Sheaf.FiniteTypeEssentiallySmall
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import SchemeTheory.Descent.Modules.FpqcFinitePresentation
public import SchemeTheory.CohomologyOfSchemes.IntegralReduction.Transport
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationBiproduct
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationColimit
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationExtension
public import Preliminaries.SheavesOfModules.ResolutionsAndBounds.BiproductQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.FiniteType
public import SchemeTheory.LimitsOfSchemes.HomGlue
public import SchemeTheory.LimitsOfSchemes.MapDescentStage
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Pullback
public import SchemeTheory.LimitsOfSchemes.Descending.ConstructibleImage
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible
public import Mathlib.Topology.Spectral.ConstructibleTopology

/-!
# The residue field of a point of a limit as a colimit of locally closed pieces of the stages

Let `S = lim Sᵢ` be a directed inverse limit of schemes with affine transition morphisms, let
`y ∈ S` and let `U₀` be an affine open of a stage `S_{i₀}` containing the image of `y`. Write
`U_k ⊆ S_k` for the preimage of `U₀` in a later stage `k`, `A_k = Γ(S_k, U_k)` and
`χ_k : A_k → κ(y)` for evaluation at `y`. Its kernel `𝔭_k` is the prime of the image `y_k` of `y`.
Then `κ(y)` is the filtered colimit of the rings `(A_k / 𝔭_k)[1/g]`, over the pairs `(k, g)`
with `g ∈ A_k`, `g(y) ≠ 0`. Geometrically, `Spec κ(y)` is the limit of the locally closed
subschemes `V(𝔭_k) ∩ D(g)` of the stages: the "irreducible locally closed neighbourhoods" of
the images of `y`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Topology

universe u

namespace AlgebraicGeometry

/-- Equal morphisms have equal `appLE` maps, whatever the proofs of the inclusions. -/
lemma Scheme.Hom.appLE_eq_of_eq {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) {U : Y.Opens}
    {V : X.Opens} (e : V ≤ f ⁻¹ᵁ U) (e' : V ≤ g ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V e' := by
  subst h; rfl

namespace ResidueFieldSpreading

variable {I : Type u} [Preorder I] (D : Iᵒᵖ ⥤ Scheme.{u}) (c : Cone D) {i₀ : I}
  (U₀ : (D.obj (op i₀)).Opens) (y : c.pt) (hy : c.π.app (op i₀) y ∈ U₀)

/-- There is at most one morphism between two stages over `i₀`. -/
instance {k k' : Over (op i₀)} : Subsingleton (k' ⟶ k) :=
  ⟨fun _ _ => Over.OverMorphism.ext (Subsingleton.elim _ _)⟩

end ResidueFieldSpreading

end AlgebraicGeometry

end
