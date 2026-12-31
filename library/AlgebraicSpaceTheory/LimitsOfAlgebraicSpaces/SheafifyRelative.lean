/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FinitePresentation/SheafifyRelative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Sheafify
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Transport

/-!
# Limit-preserving presheaves of lifts for morphisms of fppf sheaves

## Main results

* `AlgebraicGeometry.limitPreserving_sectionFiber_of_isLocallyBijective`: the presheaf of lifts of
  a section through a morphism of fppf sheaves is limit preserving if it has a locally bijective
  map from a limit-preserving presheaf.

## References

* [Stacks Project, Tag 049Q](https://stacks.math.columbia.edu/tag/049Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry

/-- The inclusion of the presheaf of lifts in the source. -/
private def sectionFiberι
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v}
    (a : F ⟶ G) (X : BigFppfOver B S hS) (y : G.obj (Opposite.op X)) :
    sectionFiber B S hS a X y ⟶ (Over.forget X).op ⋙ F where
  app _W := ↾fun x ↦ x.1
  naturality _ _ _ := rfl

/-- The presheaf of lifts of a section through a morphism of fppf sheaves is a sheaf. -/
private theorem isSheaf_sectionFiber
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type v}
    (a : F ⟶ G) (X : BigFppfOver B S hS)
    (y : G.obj (Opposite.op X))
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G) :
    Presieve.IsSheaf ((BigFppfOver.topology B S hS).over X)
      (sectionFiber B S hS a X y) := by
  let J := BigFppfOver.topology B S hS
  have hF' : Presieve.IsSheaf (J.over X) ((Over.forget X).op ⋙ F) :=
    (Over.forget X).op_comp_isSheaf_of_types (J.over X) J ⟨F, hF⟩
  have hG' : Presieve.IsSheaf (J.over X) ((Over.forget X).op ⋙ G) :=
    (Over.forget X).op_comp_isSheaf_of_types (J.over X) J ⟨G, hG⟩
  intro W R hR x hx
  obtain ⟨t, ht, htu⟩ := hF' R hR
    (x.map (sectionFiberι B S hS a X y))
    (hx.map (sectionFiberι B S hS a X y))
  have hmem : a.app (Opposite.op W.left) t =
      G.map W.hom.op y := by
    apply (hG'.isSeparated R hR).ext
    intro Y f hf
    change G.map f.left.op (a.app (Opposite.op W.left) t) =
      G.map f.left.op (G.map W.hom.op y)
    have hglue := ht f hf
    change F.map f.left.op t = (x f hf).1 at hglue
    rw [← NatTrans.naturality_apply a f.left.op t, hglue, (x f hf).2,
      ← Functor.map_comp_apply, ← op_comp, Over.w f]
  refine ⟨⟨t, hmem⟩, fun Y f hf ↦ Subtype.ext (ht f hf), ?_⟩
  intro z hz
  exact Subtype.ext (htu z.1 (fun {Y} f hf ↦ congrArg Subtype.val (hz f hf)))

/-- The presheaf of lifts of a section through a morphism of fppf sheaves is limit preserving if it
has a locally bijective map from a limit-preserving presheaf. -/
theorem limitPreserving_sectionFiber_of_isLocallyBijective
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G)
    (hF : Presheaf.IsSheaf (BigFppfOver.topology B S hS) F)
    (hG : Presheaf.IsSheaf (BigFppfOver.topology B S hS) G)
    (X : BigFppfOver B S hS) (y : G.obj (Opposite.op X))
    {P : (Over X)ᵒᵖ ⥤ Type u} (η : P ⟶ sectionFiber B S hS a X y)
    [Presheaf.IsLocallySurjective ((BigFppfOver.topology B S hS).over X) η]
    [Presheaf.IsLocallyInjective ((BigFppfOver.topology B S hS).over X) η]
    (hP : LimitPreserving.{u, u, u, u, u + 1}
      (Over.forget X ⋙ BigFppfOver.toScheme B S hS) P) :
    LimitPreserving.{u, u, u, u, u + 1}
      (Over.forget X ⋙ BigFppfOver.toScheme B S hS)
      (sectionFiber B S hS a X y) := by
  let J := BigFppfOver.topology B S hS
  let Q := sectionFiber B S hS a X y
  let e := Over.iteratedSliceEquiv X
  let K := BigFppfOver.topology B X.left.1 X.left.2
  have hcont : e.inverse.IsContinuous K (J.over X) := by
    change X.iteratedSliceBackward.IsContinuous (B.topology.over X.left)
      ((B.topology.over (B.obj hS)).over X)
    infer_instance
  have hcocont : e.inverse.IsCocontinuous K (J.over X) := by
    change X.iteratedSliceBackward.IsCocontinuous (B.topology.over X.left)
      ((B.topology.over (B.obj hS)).over X)
    infer_instance
  have hQ : Presieve.IsSheaf (J.over X) Q :=
    isSheaf_sectionFiber B S hS a X y hF hG
  have hQ' : Presieve.IsSheaf K (e.inverse.op ⋙ Q) :=
    e.inverse.op_comp_isSheaf_of_isSheaf_type (J := K) (K := J.over X) hQ
  have hsurj : Presheaf.IsLocallySurjective K (Functor.whiskerLeft e.inverse.op η) :=
    Presheaf.isLocallySurjective_whisker K (J.over X) e.inverse η
  have hinj : Presheaf.IsLocallyInjective K (Functor.whiskerLeft e.inverse.op η) :=
    Presheaf.isLocallyInjective_whisker K (J.over X) e.inverse η
  have hP' := limitPreserving_whiskerEquivalence e.symm (by rfl) P hP
  have hres := limitPreserving_of_isLocallyBijective.{u, u, u, u} B X.left.1 X.left.2
    (Functor.whiskerLeft e.inverse.op η)
    ((isSheaf_iff_isSheaf_of_type _ _).2 hQ') hP'
  exact limitPreserving_of_natIso (Functor.isoWhiskerRight e.op.unitIso.symm Q)
    (limitPreserving_whiskerEquivalence e (by rfl) (e.inverse.op ⋙ Q) hres)

end AlgebraicGeometry
