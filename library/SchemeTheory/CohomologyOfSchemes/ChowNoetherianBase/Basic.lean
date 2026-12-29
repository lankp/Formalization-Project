/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ChowNoetherianBase/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.PropertiesOfSchemes.ChowNoetherian.DenseAffineCover
public import SchemeTheory.CohomologyOfSchemes.ChowNoetherian.Gluing
public import SchemeTheory.MorphismsOfSchemes.LimitMorphismAt.Dominant
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.ConstructionsOfSchemes.SegreProdIso.Main
public import SchemeTheory.LimitsOfSchemes.ChowLemma
public import SchemeTheory.PropertiesOfSchemes.GenericPoints
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.LimitsOfSchemes.AffineIntoProjective
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense

/-!
# Chow's lemma over a Noetherian base, reduced to the affine case

**Stacks Tag 0200** says that a separated finite-type morphism `f : X ⟶ S` over a Noetherian
base admits a proper surjective modification `π : X' ⟶ X` with `X'` immersed in a projective
space over `S`, compatibly with the maps to `S`, and with `π` an isomorphism over a dense open
subscheme of `X`.

This file proves that statement from one named input,
`DCAG.AlgebraicGeometry.ChowNoetherianBase.HasAffineProjectiveImmersion S`: *every affine
scheme locally of finite type over `S` admits an immersion into some projective space over `S`,
over `S`.* Nothing else is assumed.

## Main results

* `DCAG.AlgebraicGeometry.ChowNoetherianBase.exists_chowDiagram`: Chow's lemma over a
  Noetherian base, from the input above.

## Implementation notes

The input is strictly weaker than Stacks Tag 01VS, which the source's own proof invokes: 01VS
produces the immersion for all sufficiently high powers of an arbitrary ample invertible sheaf,
while only the affine case with `L = 𝒪_X` is used, with no twist identification and no degree
bound. Isolating it that way also removes the Tag 01QE step (ampleness of the structure sheaf of
a quasi-affine scheme) from the chain.

Projective space over `S` is `AlgebraicGeometry.projectiveSpaceOver`, which is definitionally
`AlgebraicGeometry.ProjectiveSpace`; properness of its structure morphism is taken from
`AlgebraicGeometry.ProjectiveSpace.instIsProperOver` along that identification. The two
`CanonicallyOver` instances are distinct declarations, so instance search does not cross between
the spellings and `AlgebraicGeometry.isProper_projectiveSpaceOver` performs the transport once.

**No Stacks attribute for 0200 is attached here, and it is withheld deliberately.** Tag 0200 has
one labelled assertion, and the statement proved here carries `HasAffineProjectiveImmersion S`,
a hypothesis the tag does not grant. Under the covering-set rule there is therefore no covering
set, and the tag is earned the moment that hypothesis is discharged — at which point it belongs
on `DCAG.AlgebraicGeometry.ChowNoetherianBase.nonempty_chowDiagram`, whose conclusion is the
tag's assertion verbatim.

The inputs of the source's own argument resolve as follows. The Segre embedding is
`DCAG.AlgebraicGeometry.SegreProdIso.exists_segreEmbedding` (Tag 01WD, proved and tagged,
hypothesising nothing beyond the base scheme). The common affine neighbourhood of a point and
finitely many generic points is
`AlgebraicGeometry.exists_affineOpen_mem_of_genericPoints_irreducibleComponents` (Tag 01ZX,
proved and tagged). Scheme-theoretic dominance of the map to the scheme-theoretic image is
`AlgebraicGeometry.Scheme.Hom.isSchemeTheoreticallyDominant_toImage`, which makes the source's
detour through Tags 01RB and 01RG unnecessary: those two establish scheme-theoretic *density* of
the image open only to deduce that dominance back again. Tag 01QE (ampleness of the structure
sheaf of a quasi-affine scheme) drops out with the ampleness formulation of the input.

## References

* [EGA II, Theorem 5.6.1(a)]
* [Stacks Project, Tag 0200](https://stacks.math.columbia.edu/tag/0200)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace DCAG.AlgebraicGeometry.ChowNoetherianBase

universe u

/-- Properness promotes a map whose image contains a dense open to a surjection. -/
theorem surjective_of_proper_of_dense_open {X Y : Scheme.{u}} (π : Y ⟶ X) [IsProper π]
    (U : X.Opens) (s : U.toScheme ⟶ Y) (hπ : s ≫ π = U.ι) (hU : Dense (U : Set X)) :
    Surjective π := by
  have hdense : IsDominant (s ≫ π) := by
    rw [hπ]
    exact Opens.isDominant_ι hU
  have : IsDominant π := IsDominant.of_comp s π
  exact inferInstance

/-- The scheme-theoretic image of the common open has a proper chart over each member of the
cover. -/
theorem exists_chart_of_image {X S P : Scheme.{u}} (f : X ⟶ S) (q : P ⟶ S) [IsProper q]
    (U V : X.Opens) (hUV : U ≤ V) (a : U.toScheme ⟶ P) [IsImmersion a] [QuasiCompact a]
    (n : ℕ) (j : V.toScheme ⟶ projectiveSpaceOver n S) [IsImmersion j] [QuasiCompact j]
    (hj : j ≫ (projectiveSpaceOver n S ↘ S) = V.ι ≫ f) (r : P ⟶ projectiveSpaceOver n S)
    (hr : r ≫ (projectiveSpaceOver n S ↘ S) = q) (har : a ≫ r = X.homOfLE hUV ≫ j) :
    ∃ (W : Scheme.{u}) (e : W ⟶ a.image) (p : W ⟶ V.toScheme) (s : U.toScheme ⟶ W),
      IsOpenImmersion e ∧ IsProper p ∧ s ≫ e = a.toImage ∧
      s ≫ p = X.homOfLE hUV ∧ e ≫ a.imageι ≫ q = p ≫ V.ι ≫ f := by
  have hk : j.imageι.ker ≤ (a.imageι ≫ r).ker := by
    rw [Scheme.Hom.imageι, Scheme.IdealSheafData.ker_subschemeι]
    have H : (a.toImage ≫ (a.imageι ≫ r)).ker = (a.imageι ≫ r).ker := by
      rw [Scheme.Hom.ker_comp, a.toImage.ker_eq_bot, Scheme.IdealSheafData.map_bot]
    rw [← H, ← Category.assoc, a.toImage_imageι, har]
    exact Scheme.Hom.le_ker_comp _ _
  let r' : a.image ⟶ j.image := IsClosedImmersion.lift j.imageι (a.imageι ≫ r) hk
  have hr' : r' ≫ j.imageι = a.imageι ≫ r := IsClosedImmersion.lift_fac _ _ _
  have : IsProper (projectiveSpaceOver n S ↘ S) :=
    AlgebraicGeometry.isProper_projectiveSpaceOver n S
  have hr'base : r' ≫ (j.imageι ≫ (projectiveSpaceOver n S ↘ S)) = a.imageι ≫ q := by
    rw [← Category.assoc, hr', Category.assoc, hr]
  have : IsProper (r' ≫ (j.imageι ≫ (projectiveSpaceOver n S ↘ S))) := by
    rw [hr'base]; infer_instance
  have : IsProper r' := IsProper.of_comp r' (j.imageι ≫ (projectiveSpaceOver n S ↘ S))
  have ha : a.toImage ≫ r' = X.homOfLE hUV ≫ j.toImage := by
    apply (cancel_mono j.imageι).mp
    rw [Category.assoc, hr', ← Category.assoc, a.toImage_imageι, Category.assoc,
      j.toImage_imageι, har]
  refine ⟨pullback r' j.toImage, pullback.fst _ _, pullback.snd _ _,
    pullback.lift a.toImage (X.homOfLE hUV) ha, inferInstance, inferInstance,
    pullback.lift_fst _ _ _, pullback.lift_snd _ _ _, ?_⟩
  rw [← hr'base, pullback.condition_assoc]
  simp only [Scheme.Hom.toImage_imageι_assoc]
  rw [hj]

end DCAG.AlgebraicGeometry.ChowNoetherianBase

end
