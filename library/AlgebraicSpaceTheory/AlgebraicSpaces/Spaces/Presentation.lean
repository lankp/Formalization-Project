/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Presentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation.Surjective
public import Preliminaries.SitesAndSheaves.KernelPairCoequalizer

/-!
# A sheaf with an étale chart is the quotient by its kernel pair

Let `F` be a sheaf on the big fppf site of a scheme `S`, let `f : h_U ⟶ F` be representable,
surjective and étale, and let `h_R = h_U ×[F] h_U`.  Then `F` is the quotient of `U` by `R` in the
category of sheaves.

## Main results

* `AlgebraicGeometry.BigFppfSite.hasTerminal_schemes`: a big fppf site has a terminal object.
* `AlgebraicGeometry.BigFppfSite.generate_singleton_mem_topology`: a surjective étale morphism of a
  big fppf site generates a covering sieve.
* `AlgebraicGeometry.existsUnique_desc_of_surjective_etale_atlas`: `F` is the quotient of `U` by
  `R`.
* `AlgebraicGeometry.isAlgebraicSpace_of_iso`: a presheaf that is isomorphic to an algebraic space
  is an algebraic space.
* `AlgebraicGeometry.isAlgebraicSpace_of_surjective_etale_atlas_of_isAlgebraicSpace_quotient`: `F`
  is an algebraic space if some algebraic space is the quotient of `U` by `R`.

## References

* [Stacks Project, Tag 0BGQ](https://stacks.math.columbia.edu/tag/0BGQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- The terminal scheme has size `ℵ₀`. -/
private theorem size_terminal : (⊤_ Scheme.{u}).size = Cardinal.aleph0 := by
  rw [Scheme.size_congr (terminalIsTerminal.uniqueUpToIso specULiftZIsTerminal), Scheme.size_Spec]
  simp

/-- The schemes of a big fppf site are closed under limits of empty shape. -/
instance BigFppfSite.isClosedUnderLimitsOfShape_of_isEmpty (B : BigFppfSite.{u}) {J : Type*}
    [Category J] [IsEmpty J] :
    ObjectProperty.IsClosedUnderLimitsOfShape (schemeSizeBelow B.cutoff) J := by
  apply ObjectProperty.IsClosedUnderLimitsOfShape.mk'
  rintro _ ⟨F, _⟩
  change (limit F).size < B.cutoff
  exact ((Scheme.size_congr ((isLimitEquivIsTerminalOfIsEmpty Scheme (limit.cone F)
    (limit.isLimit F)).uniqueUpToIso terminalIsTerminal)).trans size_terminal).trans_lt
      B.aleph0_lt_cutoff

/-- A big fppf site has a terminal object. -/
instance BigFppfSite.hasTerminal_schemes (B : BigFppfSite.{u}) : HasTerminal B.Schemes :=
  inferInstance

/-- A surjective étale morphism of a big fppf site generates a covering sieve. -/
theorem BigFppfSite.generate_singleton_mem_topology (B : BigFppfSite.{u}) {X Y : B.Schemes}
    (f : Y ⟶ X) (hs : Surjective (B.inclusion.map f)) (he : Etale (B.inclusion.map f)) :
    Sieve.generate (Presieve.singleton f) ∈ B.topology X :=
  B.generate_singleton_mem_topology_of_flat f inferInstance inferInstance hs

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Let `F` be a sheaf on the big fppf site of `S`, let `f : h_U ⟶ F` be representable, surjective
and étale, and let `h_R` be the kernel pair of `f`, with projections `s` and `t`.  Every morphism
from `h_U` to a sheaf that agrees on `s` and `t` factors uniquely through `f`. -/
theorem existsUnique_desc_of_surjective_etale_atlas
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {U R : BigFppfOver B S hS} (f : yoneda.obj U ⟶ F) {s t : R ⟶ U}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f)
    (hsurj : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f)
    (hetale : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f)
    {G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    (k : yoneda.obj U ⟶ G) (hk : yoneda.map s ≫ k = yoneda.map t ≫ k) :
    ∃! d : F ⟶ G, f ≫ d = k := by
  have hyon := BigFppfOver.isSheaf_yoneda_obj B S hS
  let ff : (⟨_, hyon U⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ ⟨F, hF⟩ := ⟨f⟩
  let sf : (⟨_, hyon R⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ ⟨_, hyon U⟩ :=
    ⟨yoneda.map s⟩
  let tf : (⟨_, hyon R⟩ : Sheaf (BigFppfOver.topology B S hS) (Type u)) ⟶ ⟨_, hyon U⟩ :=
    ⟨yoneda.map t⟩
  have hcolim : IsColimit (Cofork.ofπ ff (Sheaf.hom_ext hR.w : sf ≫ ff = tf ≫ ff)) :=
    Sheaf.isColimitCoforkOfKernelPair sf tf ff _
      (fun T ↦ Types.exists_of_isPullback (hR.map ((evaluation _ (Type u)).obj (op T))))
      (isLocallySurjective_of_surjective_etale B S hS f hsurj hetale)
  obtain ⟨d, hd, hd'⟩ := Cofork.IsColimit.existsUnique hcolim (W := ⟨G, hG⟩) ⟨k⟩ (Sheaf.hom_ext hk)
  exact ⟨d.hom, congrArg (·.hom) hd, fun e he ↦ congrArg (·.hom) (hd' ⟨e⟩ (Sheaf.hom_ext he))⟩

/-- Let `F` be a sheaf on the big fppf site of `S`, let `f : h_U ⟶ F` be representable, surjective
and étale, and let `h_R` be the kernel pair of `f`.  If an algebraic space `Q` over `S` with a
morphism `q : h_U ⟶ Q` has the universal property of the quotient of `U` by `R`, then `F` is an
algebraic space over `S`. -/
theorem isAlgebraicSpace_of_surjective_etale_atlas_of_isAlgebraicSpace_quotient
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    {U R : BigFppfOver B S hS} (f : yoneda.obj U ⟶ F) {s t : R ⟶ U}
    (hR : IsPullback (yoneda.map s) (yoneda.map t) f f)
    (hsurj : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f)
    (hetale : MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS)) f)
    {Q : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hQ : IsAlgebraicSpace B S hS Q)
    (q : yoneda.obj U ⟶ Q) (wq : yoneda.map s ≫ q = yoneda.map t ≫ q)
    (hquniv : ∀ G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u,
      Presheaf.IsSheaf (BigFppfOver.topology B S hS) G →
      ∀ k : yoneda.obj U ⟶ G, yoneda.map s ≫ k = yoneda.map t ≫ k →
        ∃! d : Q ⟶ G, q ≫ d = k) :
    IsAlgebraicSpace B S hS F := by
  obtain ⟨m, hm, -⟩ :=
    existsUnique_desc_of_surjective_etale_atlas B S hS hF f hR hsurj hetale hQ.isSheaf q wq
  obtain ⟨d, hd, -⟩ := hquniv F hF f hR.w
  refine isAlgebraicSpace_of_iso B S hS ⟨m, d, ?_, ?_⟩ hQ
  · exact (existsUnique_desc_of_surjective_etale_atlas B S hS hF f hR hsurj hetale hF f
      hR.w).unique (by rw [← Category.assoc, hm, hd]) (Category.comp_id f)
  · exact (hquniv Q hQ.isSheaf q wq).unique (by rw [← Category.assoc, hd, hm])
      (Category.comp_id q)

end AlgebraicGeometry
