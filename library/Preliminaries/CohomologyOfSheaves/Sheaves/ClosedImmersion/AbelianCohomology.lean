/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/ClosedImmersion/AbelianCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SitesAndSheaves.LocalImageSheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# Cohomology of abelian sheaves along a closed immersion

Let `i : Z ⟶ X` be a closed embedding of topological spaces. The direct image `i_*` of abelian
sheaves is exact, and `H^p(Z, F) ≅ H^p(X, i_* F)` in every degree, naturally in `F`.

## Main definitions

* `DCAG.ClosedImmersion.abelianSheafPushforward`: the direct image of abelian sheaves along a
  continuous map.
* `DCAG.ClosedImmersion.constantSheafPushforwardHom`: the map from the constant sheaf on `X` to the
  direct image of the constant sheaf on `Z`.
* `DCAG.ClosedImmersion.cohomologyPushforwardComparison`: the comparison `H^p(Z, F) ⟶ H^p(X, i_* F)`
  for an exact direct image.
* `DCAG.ClosedImmersion.HasCohomologyPushforwardIso`: the direct image is exact and this comparison
  is an isomorphism.
* `DCAG.ClosedImmersion.cohomologyPushforwardIso`: the isomorphism for a closed embedding.

## Main results

* `DCAG.ClosedImmersion.hasCohomologyPushforwardIso_of_isClosedEmbedding`: a closed embedding has
  these two properties.

## Implementation notes

Cohomology is `Ext` out of the constant sheaf of integers. The functor `i_*` has a left adjoint,
which sends a sheaf on `X` to the restriction of its largest quotient supported on `Z`. It is exact,
so the adjunction extends to the derived categories, and the comparison is an isomorphism in every
degree since it is one in degree zero.

## References

* [Stacks Project, Tag 02UV](https://stacks.math.columbia.edu/tag/02UV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u w w'

namespace DCAG.ClosedImmersion

/-- The direct image of abelian sheaves, as a functor of sheaves on the sites of opens. It is
reducible since it is `TopCat.Sheaf.pushforward AddCommGrpCat i`. -/
public abbrev abelianSheafPushforward {X Z : TopCat.{u}} (i : Z ⟶ X) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w} ⥤
      CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w} :=
  (Opens.map i).sheafPushforwardContinuous AddCommGrpCat.{w}
    (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z)

variable {X Z : TopCat.{u}}
    [hSheafZ : HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}]
    [hSheafX : HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]

/-- The map from the constant sheaf on `X` to the direct image of the constant sheaf on `Z`, adjoint
to the unit of the constant sheaf on `Z`. -/
public noncomputable def constantSheafPushforwardHom (i : Z ⟶ X) (A : AddCommGrpCat.{w}) :
    (constantSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj A ⟶
      (abelianSheafPushforward.{u, w} i).obj
        ((constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w}).obj A) :=
  ((constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{w}
    (isTerminalTop : IsTerminal (⊤ : Opens X))).homEquiv _ _).symm
      ((constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{w}
        (isTerminalTop : IsTerminal (⊤ : Opens Z))).unit.app A)

/-- The direct image of abelian sheaves is additive. -/
public instance additive_abelianSheafPushforward (i : Z ⟶ X) :
    (abelianSheafPushforward.{u, w} i).Additive where
  map_add := by
    intro F G f g
    apply CategoryTheory.Sheaf.hom_ext
    ext U x
    rfl

variable
    [hExtZ : HasExt.{w'}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w})]
    [hExtX : HasExt.{w'}
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})]

-- `Sheaf.functorH` has to unfold to `Abelian.Ext` in the statement of naturality.
attribute [local implicit_reducible] CategoryTheory.Sheaf.functorH in
/-- The comparison `H^p(Z, F) ⟶ H^p(X, i_* F)` for an exact direct image: a class in `Ext` is sent
to its image under `i_*`, composed with the map of constant sheaves. -/
public noncomputable def cohomologyPushforwardComparison (i : Z ⟶ X)
    [PreservesFiniteLimits (abelianSheafPushforward.{u, w} i)]
    [PreservesFiniteColimits (abelianSheafPushforward.{u, w} i)] (p : ℕ) :
    (@CategoryTheory.Sheaf.functorH _ _ (Opens.grothendieckTopology Z)
      hSheafZ hExtZ p) ⟶
      abelianSheafPushforward.{u, w} i ⋙
        (@CategoryTheory.Sheaf.functorH _ _ (Opens.grothendieckTopology X)
          hSheafX hExtX p) where
  app F := AddCommGrpCat.ofHom
    (((@Abelian.Ext.mk₀ _ _ _ hExtX _ _
      (constantSheafPushforwardHom i (AddCommGrpCat.of (ULift.{w} ℤ)))).precomp.{w'} _
        (zero_add p)).comp
          ((abelianSheafPushforward.{u, w} i).mapExtAddHom.{w', w'} _ F p))
  naturality {F G} f := by
    apply AddCommGrpCat.ext
    intro x
    change (Abelian.Ext.mk₀ (constantSheafPushforwardHom i (AddCommGrpCat.of (ULift.{w} ℤ)))).comp
      ((x.comp (Abelian.Ext.mk₀ f) (add_zero p)).mapExactFunctor
        (abelianSheafPushforward.{u, w} i)) (zero_add p) =
      ((Abelian.Ext.mk₀ (constantSheafPushforwardHom i (AddCommGrpCat.of (ULift.{w} ℤ)))).comp
        (x.mapExactFunctor (abelianSheafPushforward.{u, w} i)) (zero_add p)).comp
          (Abelian.Ext.mk₀ ((abelianSheafPushforward.{u, w} i).map f)) (add_zero p)
    rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_mk₀,
      Abelian.Ext.comp_assoc_of_third_deg_zero]

/-- The direct image along `i` is exact and the comparison `H^p(Z, F) ⟶ H^p(X, i_* F)` is an
isomorphism in every degree. -/
public structure HasCohomologyPushforwardIso (i : Z ⟶ X) : Prop where
  /-- Pushforward of abelian sheaves along `i` preserves finite limits. -/
  preservesFiniteLimits : PreservesFiniteLimits (abelianSheafPushforward.{u, w} i)
  /-- Pushforward of abelian sheaves along `i` preserves finite colimits. -/
  preservesFiniteColimits : PreservesFiniteColimits (abelianSheafPushforward.{u, w} i)
  /-- The comparison map `H^p(Z, F) ⟶ H^p(X, i_* F)` is an isomorphism for every `p`. -/
  isIso (p : ℕ) :
    letI := preservesFiniteLimits
    letI := preservesFiniteColimits
    IsIso (cohomologyPushforwardComparison (hExtZ := hExtZ) (hExtX := hExtX) i p)

open ZeroObject
attribute [local instance] Classical.propDecidable

private def complementOpen {X Z : TopCat.{u}} (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i) :
    Opens X := ⟨(Set.range i)ᶜ, hi.isClosed_range.isOpen_compl⟩

private abbrev closedPushforward {X Z : TopCat.{u}} (i : Z ⟶ X) :
    Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w} ⥤
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w} :=
  (Opens.map i).sheafPushforwardContinuous _ _ _

private lemma closedPushforward_supported {X Z : TopCat.{u}} (i : Z ⟶ X)
    (hi : Topology.IsClosedEmbedding i)
    (G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w})
    (V : (Opens X)ᵒᵖ) (hV : V.unop ≤ complementOpen i hi) :
    IsZero (((closedPushforward i).obj G).obj.obj V) := by
  apply (TopCat.Sheaf.isTerminalOfEqEmpty G ?_).isZero
  exact le_antisymm (fun z hz ↦ (hV hz ⟨z, rfl⟩).elim) bot_le

section LocalImage
universe v
variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
private lemma sheafification_isZero [HasSheafify J AddCommGrpCat.{w}]
    (P : Cᵒᵖ ⥤ AddCommGrpCat.{w}) (U : C)
    (hP : ∀ (V : C) (_ : V ⟶ U), IsZero (P.obj (op V))) :
    IsZero (((presheafToSheaf J AddCommGrpCat.{w}).obj P).obj.obj (op U)) := by
  let G := (presheafToSheaf J AddCommGrpCat.{w}).obj P
  have := DCAG.Sheafification.isLocallySurjective_toSheafify_addCommGrp J P
  have hG : Presieve.IsSheaf J (G.obj ⋙ forget AddCommGrpCat.{w}) :=
    (isSheaf_iff_isSheaf_of_type _ _).mp
      (Presheaf.isSheaf_comp_of_isSheaf J G.obj (forget AddCommGrpCat.{w}) G.property)
  have hz (s : G.obj.obj (op U)) : s = 0 := by
    apply (hG.isSeparated _ (Presheaf.imageSieve_mem J (toSheafify J P) s)).ext
    rintro V g ⟨t, ht⟩
    change G.obj.map g.op s = G.obj.map g.op 0
    have : Subsingleton (P.obj (op V)) := AddCommGrpCat.subsingleton_of_isZero (hP V g)
    rw [← ht, Subsingleton.elim t 0, map_zero, map_zero]
  exact AddCommGrpCat.isZero_iff_subsingleton.mpr ⟨fun a b ↦ (hz a).trans (hz b).symm⟩

private lemma isLocallySurjective_map_abelianSheafPushforward
    {X Z : TopCat.{u}} (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i)
    {F G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w}} (f : F ⟶ G)
    [Sheaf.IsLocallySurjective f] :
    Sheaf.IsLocallySurjective ((abelianSheafPushforward.{u,w} i).map f) := by
  constructor
  intro U s
  change G.obj.obj (op ((Opens.map i).obj U)) at s
  change Presheaf.imageSieve (Functor.whiskerLeft (Opens.map i).op f.hom) s ∈ _
  rw [Opens.mem_grothendieckTopology]
  intro x hx
  by_cases hxi : x ∈ Set.range i
  · obtain ⟨z, rfl⟩ := hxi
    have hs := Presheaf.imageSieve_mem (Opens.grothendieckTopology Z) f.hom s
    rw [Opens.mem_grothendieckTopology] at hs
    obtain ⟨V, g, ⟨t, ht⟩, hz⟩ := hs z hx
    let W := hi.isInducing.functor.obj V ⊓ U
    have hWV : (Opens.map i).obj W = V := by
      change (Opens.map i).obj (hi.isInducing.functorObj V) ⊓ (Opens.map i).obj U = V
      rw [hi.isInducing.map_functorObj, inf_eq_left.mpr g.le]
    refine ⟨W, homOfLE inf_le_right, ?_, ⟨?_, hx⟩⟩
    · refine ⟨F.obj.map (eqToHom hWV).op t, ?_⟩
      change f.hom.app _ (F.obj.map (eqToHom hWV).op t) =
        G.obj.map ((Opens.map i).map (homOfLE inf_le_right)).op s
      rw [← ConcreteCategory.comp_apply, f.hom.naturality, ConcreteCategory.comp_apply, ht,
        ← ConcreteCategory.comp_apply, ← G.obj.map_comp]
      congr 2
    · exact (hi.isInducing.mem_functorObj_iff V).mpr hz
  · have : Subsingleton (G.obj.obj (op ((Opens.map i).obj (complementOpen i hi ⊓ U)))) :=
      AddCommGrpCat.subsingleton_of_isZero
        (closedPushforward_supported i hi G (op _) inf_le_left)
    exact ⟨complementOpen i hi ⊓ U, homOfLE inf_le_right, ⟨0, Subsingleton.elim _ _⟩, ⟨hxi, hx⟩⟩

private lemma closedPushforward_preservesEpimorphisms
    {X Z : TopCat.{u}} [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}]
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i) :
    (abelianSheafPushforward.{u,w} i).PreservesEpimorphisms := by
  constructor
  intro F G f hf
  have := DCAG.Sites.LocalImage.epi_localSurjective (Opens.grothendieckTopology Z) f
  have := isLocallySurjective_map_abelianSheafPushforward i hi f
  let : (Opens.grothendieckTopology X).HasSheafCompose (forget AddCommGrpCat.{w}) :=
    ⟨fun F hF ↦ Presheaf.isSheaf_comp_of_isSheaf _ _ _ hF⟩
  exact Sheaf.epi_of_isLocallySurjective _

private lemma closedPushforward_preservesFiniteColimits
    {X Z : TopCat.{u}} [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}]
    [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i)
    [PreservesFiniteLimits (abelianSheafPushforward.{u, w} i)] :
    PreservesFiniteColimits (abelianSheafPushforward.{u,w} i) := by
  let T := abelianSheafPushforward.{u,w} i
  have := closedPushforward_preservesEpimorphisms i hi
  apply (T.preservesFiniteColimits_tfae.out 1 4).mp
  intro S hS
  have : Epi S.g := hS.epi_g
  have : PreservesLimitsOfShape WalkingParallelPair T :=
    PreservesFiniteLimits.preservesFiniteLimits _
  exact ⟨ShortComplex.exact_of_f_is_kernel _ (KernelFork.mapIsLimit _ hS.fIsKernel T),
    inferInstance⟩

end LocalImage
section KillSectionsOnAnOpen
variable {X : TopCat.{u}} (U : Opens X)
private def killObj (F : X.Presheaf AddCommGrpCat.{w}) (V : (Opens X)ᵒᵖ) : AddCommGrpCat.{w} :=
  if V.unop ≤ U then 0 else F.obj V

private lemma killObj_out (F : X.Presheaf AddCommGrpCat.{w}) (V : (Opens X)ᵒᵖ) (h : ¬ V.unop ≤ U) :
    killObj U F V = F.obj V := ite_eq_right h

private lemma killObj_zero (F : X.Presheaf AddCommGrpCat.{w}) (V : (Opens X)ᵒᵖ) (h : V.unop ≤ U) :
    IsZero (killObj U F V) := by
  rw [killObj, ite_eq_left h]
  exact isZero_zero _

private def killMap (F : X.Presheaf AddCommGrpCat.{w}) {V W : (Opens X)ᵒᵖ} (g : V ⟶ W) :
    killObj U F V ⟶ killObj U F W :=
  if hW : W.unop ≤ U then 0 else
    eqToHom (killObj_out U F V (fun hV ↦ hW (g.unop.le.trans hV))) ≫ F.map g ≫
      eqToHom (killObj_out U F W hW).symm

private def killPresheaf (F : X.Presheaf AddCommGrpCat.{w}) : X.Presheaf AddCommGrpCat.{w} where
  obj := killObj U F
  map := killMap U F
  map_id V := by
    by_cases hV : V.unop ≤ U
    · exact (killObj_zero U F V hV).eq_of_tgt _ _
    · simp [killMap, hV]
  map_comp {V W T} f g := by
    by_cases hT : T.unop ≤ U
    · exact (killObj_zero U F T hT).eq_of_tgt _ _
    · have hW : ¬ W.unop ≤ U := fun h ↦ hT (g.unop.le.trans h)
      simp [killMap, hT, hW]

-- The values of `killPresheaf U F` have to unfold to `killObj U F` in the morphisms `eqToHom`.
attribute [local implicit_reducible] killPresheaf

private def killπ (F : X.Presheaf AddCommGrpCat.{w}) : F ⟶ killPresheaf U F where
  app V := if hV : V.unop ≤ U then 0 else eqToHom (killObj_out U F V hV).symm
  naturality {V W} g := by
    by_cases hW : W.unop ≤ U
    · exact (killObj_zero U F W hW).eq_of_tgt _ _
    · have hV : ¬ V.unop ≤ U := fun h ↦ hW (g.unop.le.trans h)
      change F.map g ≫ _ = _ ≫ killMap U F g
      simp [hV, hW, killMap]

private instance killπ_epi (F : X.Presheaf AddCommGrpCat.{w}) : Epi (killπ U F) := by
  have (V : (Opens X)ᵒᵖ) : Epi ((killπ U F).app V) := by
    by_cases hV : V.unop ≤ U
    · exact (killObj_zero U F V hV).epi _
    · dsimp [killπ]
      rw [dite_eq_right hV]
      infer_instance
  exact NatTrans.epi_of_epi_app _

private def killMapNat {F G : X.Presheaf AddCommGrpCat.{w}} (f : F ⟶ G) :
    killPresheaf U F ⟶ killPresheaf U G where
  app V := if hV : V.unop ≤ U then 0 else
    eqToHom (killObj_out U F V hV) ≫ f.app V ≫ eqToHom (killObj_out U G V hV).symm
  naturality {V W} g := by
    by_cases hW : W.unop ≤ U
    · exact (killObj_zero U G W hW).eq_of_tgt _ _
    · have hV : ¬ V.unop ≤ U := fun h ↦ hW (g.unop.le.trans h)
      change killMap U F g ≫ _ = _ ≫ killMap U G g
      simp only [killMap, dite_eq_right hW, dite_eq_right hV, Category.assoc,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [f.naturality_assoc]

attribute [local implicit_reducible] killMapNat

private lemma killπ_naturality {F G : X.Presheaf AddCommGrpCat.{w}} (f : F ⟶ G) :
    killπ U F ≫ killMapNat U f = f ≫ killπ U G := by
  apply NatTrans.ext
  funext V
  by_cases hV : V.unop ≤ U
  · exact (killObj_zero U G V hV).eq_of_tgt _ _
  · simp [killπ, killMapNat, hV]

private def killFunctor : X.Presheaf AddCommGrpCat.{w} ⥤ X.Presheaf AddCommGrpCat.{w} where
  obj := killPresheaf U
  map := killMapNat U
  map_id F := by
    apply (cancel_epi (killπ U F)).mp
    simp [killπ_naturality]
  map_comp f g := by
    apply (cancel_epi (killπ U _)).mp
    rw [killπ_naturality, ← Category.assoc, killπ_naturality]
    simp only [Category.assoc, killπ_naturality]

private lemma killPreservesLimits : PreservesLimitsOfSize.{0,0} (killFunctor.{u,w} U) := by
  apply preservesLimits_of_evaluation
  intro V
  by_cases hV : V.unop ≤ U
  · constructor
    intro J inst
    constructor
    intro D
    constructor
    intro c hc
    exact ⟨{
      lift := fun s ↦ (killObj_zero U c.pt V hV).from_ _
      fac := fun s j ↦ (killObj_zero U (D.obj j) V hV).eq_of_tgt _ _
      uniq := fun s m hm ↦ (killObj_zero U c.pt V hV).eq_of_tgt _ _ }⟩
  · let e : killFunctor U ⋙ (evaluation _ _).obj V ≅ (evaluation _ _).obj V :=
      NatIso.ofComponents (fun F ↦ eqToIso (killObj_out U F V hV)) (by
        intro F G f
        change (killMapNat U f).app V ≫ eqToHom (killObj_out U G V hV) =
          eqToHom (killObj_out U F V hV) ≫ f.app V
        simp [killMapNat, hV])
    have : PreservesLimitsOfSize.{0,0}
        ((evaluation (Opens X)ᵒᵖ AddCommGrpCat.{w}).obj V) := ⟨by intros; infer_instance⟩
    exact preservesLimits_of_natIso e.symm

private def killLift {F G : X.Presheaf AddCommGrpCat.{w}}
    (hG : ∀ V : (Opens X)ᵒᵖ, V.unop ≤ U → IsZero (G.obj V)) (f : F ⟶ G) :
    killPresheaf U F ⟶ G where
  app V := if hV : V.unop ≤ U then 0 else eqToHom (killObj_out U F V hV) ≫ f.app V
  naturality {V W} g := by
    by_cases hW : W.unop ≤ U
    · exact (hG W hW).eq_of_tgt _ _
    · have hV : ¬ V.unop ≤ U := fun h ↦ hW (g.unop.le.trans h)
      change killMap U F g ≫ _ = _ ≫ G.map g
      simp only [killMap, dite_eq_right hW, dite_eq_right hV, Category.assoc, eqToHom_trans_assoc,
        eqToHom_refl, Category.id_comp]
      rw [f.naturality]

private lemma killLift_fac {F G : X.Presheaf AddCommGrpCat.{w}}
    (hG : ∀ V : (Opens X)ᵒᵖ, V.unop ≤ U → IsZero (G.obj V)) (f : F ⟶ G) :
    killπ U F ≫ killLift U hG f = f := by
  apply NatTrans.ext
  funext V
  by_cases hV : V.unop ≤ U
  · exact (hG V hV).eq_of_tgt _ _
  · simp [killπ, killLift, hV]

end KillSectionsOnAnOpen

section Realization
variable {X Z : TopCat.{u}} (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i)
private lemma closedExt_inf (U V : Opens Z) :
    hi.isInducing.functor.obj (U ⊓ V) = hi.isInducing.functor.obj U ⊓ hi.isInducing.functor.obj V :=
  hi.isInducing.opensGI.gc.u_inf

private lemma closedExt_mem (U : Opens Z) {x : X} (hx : x ∉ Set.range i) :
    x ∈ hi.isInducing.functor.obj U := by
  have h : complementOpen i hi ≤ hi.isInducing.functorObj U :=
    hi.isInducing.le_functorObj_iff.mpr fun z hz ↦ (hz ⟨z, rfl⟩).elim
  exact h hx

private lemma closedExt_iSup {ι : Type u} [Nonempty ι] (U : ι → Opens Z) :
    hi.isInducing.functor.obj (iSup U) = ⨆ a, hi.isInducing.functor.obj (U a) := by
  apply le_antisymm
  · intro x hx
    apply Opens.mem_iSup.mpr
    by_cases h : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := h
      obtain ⟨a, ha⟩ := Opens.mem_iSup.mp ((hi.isInducing.mem_functorObj_iff (iSup U)).mp hx)
      exact ⟨a, (hi.isInducing.mem_functorObj_iff (U a)).mpr ha⟩
    · exact ⟨Classical.arbitrary ι, closedExt_mem i hi _ h⟩
  · intro x hx
    obtain ⟨a, ha⟩ := Opens.mem_iSup.mp hx
    exact (hi.isInducing.functor.map (homOfLE (le_iSup U a))).le ha

private lemma isCompatible_functorObj (K : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    {ι : Type u} (U : ι → Opens Z)
    (s : ∀ a, ToType (((hi.isInducing.functor.op ⋙ K.obj) ⋙ forget AddCommGrpCat.{w}).obj
      (op (U a))))
    (hs : TopCat.Presheaf.IsCompatible
      ((hi.isInducing.functor.op ⋙ K.obj) ⋙ forget AddCommGrpCat.{w}) U s) :
    TopCat.Presheaf.IsCompatible (X := X) (K.obj ⋙ forget AddCommGrpCat.{w})
      (fun a ↦ hi.isInducing.functor.obj (U a)) s := by
  intro a b
  let R := hi.isInducing.functor
  have e := closedExt_inf i hi (U a) (U b)
  have h' := congrArg (K.obj.map (eqToHom e.symm).op) (hs a b)
  change K.obj.map (eqToHom e.symm).op
      (K.obj.map (R.map (Opens.infLELeft (U a) (U b))).op (s a)) =
    K.obj.map (eqToHom e.symm).op
      (K.obj.map (R.map (Opens.infLERight (U a) (U b))).op (s b)) at h'
  exact (K.obj.map_comp_apply (R.map (Opens.infLELeft (U a) (U b))).op
    (eqToHom e.symm).op (s a)).trans (h'.trans
      (K.obj.map_comp_apply (R.map (Opens.infLERight (U a) (U b))).op
        (eqToHom e.symm).op (s b)).symm)

private lemma realize_isSheaf (K : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (hK : IsZero (K.obj.obj (op (hi.isInducing.functor.obj ⊥)))) :
    Presheaf.IsSheaf (Opens.grothendieckTopology Z) (hi.isInducing.functor.op ⋙ K.obj) := by
  let R := hi.isInducing.functor
  let F : X.Presheaf (Type w) := K.obj ⋙ forget AddCommGrpCat.{w}
  have hF : F.IsSheaf := Presheaf.isSheaf_comp_of_isSheaf _ _ _ K.property
  apply Presheaf.isSheaf_of_isSheaf_comp _ (s := forget AddCommGrpCat.{w})
  apply TopCat.Presheaf.isSheaf_of_isSheafUniqueGluing_types
  intro ι U s hs
  by_cases hι : Nonempty ι
  · let W (a : ι) := R.obj (U a)
    have he : R.obj (iSup U) = iSup W := closedExt_iSup i hi U
    have hc : TopCat.Presheaf.IsCompatible F W s := isCompatible_functorObj i hi K U s hs
    obtain ⟨t, ht, huniq⟩ := hF.isSheafUniqueGluing_types s hc
    refine ⟨K.obj.map (eqToHom he).op t, ?_, ?_⟩
    · intro a
      change K.obj.map (R.map (Opens.leSupr U a)).op (K.obj.map (eqToHom he).op t) = s a
      rw [← ConcreteCategory.comp_apply, ← K.obj.map_comp]
      exact ht a
    · intro t' ht'
      have ht'' : TopCat.Presheaf.IsGluing F W s (K.obj.map (eqToHom he.symm).op t') := by
        intro a
        change K.obj.map (Opens.leSupr W a).op (K.obj.map (eqToHom he.symm).op t') = s a
        rw [← ConcreteCategory.comp_apply, ← K.obj.map_comp]
        exact ht' a
      have hh := congrArg (K.obj.map (eqToHom he).op) (huniq _ ht'')
      simpa only [← ConcreteCategory.comp_apply, ← K.obj.map_comp, ← op_comp, eqToHom_trans,
        eqToHom_refl, op_id, K.obj.map_id, ConcreteCategory.id_apply] using hh
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    have : Subsingleton (K.obj.obj (op (R.obj (iSup U)))) :=
      AddCommGrpCat.subsingleton_of_isZero (by simpa only [iSup_of_empty U] using hK)
    exact ⟨0, isEmptyElim, fun _ _ ↦ @Subsingleton.elim _ this _ _⟩

private lemma closedExt_map (U : Opens X) :
    hi.isInducing.functor.obj ((Opens.map i).obj U) = U ⊔ hi.isInducing.functor.obj ⊥ := by
  apply le_antisymm
  · intro x hx
    by_cases h : x ∈ Set.range i
    · obtain ⟨z, rfl⟩ := h
      exact Or.inl ((hi.isInducing.mem_functorObj_iff _).mp hx)
    · exact Or.inr (closedExt_mem i hi _ h)
  · exact sup_le (hi.isInducing.adjunction.unit.app U).le
      (hi.isInducing.functor.map (homOfLE bot_le)).le

private def realization
    (K : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (hK : ∀ U : Opens X, (Opens.map i).obj U = ⊥ → IsZero (K.obj.obj (op U))) :
    Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w} :=
  ⟨hi.isInducing.functor.op ⋙ K.obj,
    realize_isSheaf i hi K (hK _ (hi.isInducing.map_functorObj ⊥))⟩

private lemma supported_map_isIso
    (K : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (hK : ∀ U : Opens X, (Opens.map i).obj U = ⊥ → IsZero (K.obj.obj (op U)))
    (V : Opens X) : IsIso (K.obj.map (hi.isInducing.adjunction.unit.app V).op) := by
  let W := hi.isInducing.functor.obj ⊥
  have hW : (Opens.map i).obj W = ⊥ := hi.isInducing.map_functorObj ⊥
  have hVW : (Opens.map i).obj (V ⊓ W) = ⊥ :=
    le_antisymm (((Opens.map i).map (homOfLE inf_le_right)).le.trans hW.le) bot_le
  have hpb := IsPullback.of_isLimit (TopCat.Sheaf.isLimitPullbackCone K V W)
  have : IsIso (K.obj.map (homOfLE (le_sup_left : V ≤ V ⊔ W)).op) :=
    hpb.isIso_fst_of_isIso (by exact (hK _ hW).isIso (hK _ hVW) _)
  have heq : K.obj.map (hi.isInducing.adjunction.unit.app V).op =
      K.obj.map (eqToHom (congrArg op (closedExt_map i hi V))) ≫
        K.obj.map (homOfLE (le_sup_left : V ≤ V ⊔ W)).op := by
    rw [← K.obj.map_comp]
    congr 1
  rw [heq]
  infer_instance

private def realizationPushforwardIso
    (K : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (hK : ∀ U : Opens X, (Opens.map i).obj U = ⊥ → IsZero (K.obj.obj (op U))) :
    ((Opens.map i).sheafPushforwardContinuous AddCommGrpCat.{w}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z)).obj
        (realization i hi K hK) ≅ K := by
  let f : ((Opens.map i).sheafPushforwardContinuous AddCommGrpCat.{w}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z)).obj
        (realization i hi K hK) ⟶ K :=
    ⟨{ app := fun U ↦ K.obj.map (hi.isInducing.adjunction.unit.app U.unop).op
       naturality := by
         intro A B g
         change K.obj.map _ ≫ K.obj.map _ = K.obj.map _ ≫ K.obj.map _
         rw [← K.obj.map_comp, ← K.obj.map_comp]
         congr 1 }⟩
  have (U : (Opens X)ᵒᵖ) : IsIso (f.hom.app U) := supported_map_isIso i hi K hK U.unop
  have : IsIso f.hom := NatIso.isIso_of_isIso_app _
  have : IsIso ((sheafToPresheaf _ _).map f) := ‹IsIso f.hom›
  have : IsIso f := isIso_of_reflects_iso f (sheafToPresheaf _ _)
  exact asIso f

end Realization

section ExtOfAnAdjunction
universe v
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]
private def complexAdj (adj : F ⊣ G) :
    F.mapHomologicalComplex (.up ℤ) ⊣ G.mapHomologicalComplex (.up ℤ) :=
  Adjunction.mkOfUnitCounit {
    unit := (Functor.mapHomologicalComplexIdIso C (.up ℤ)).inv ≫
      NatTrans.mapHomologicalComplex adj.unit (.up ℤ) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).inv
    counit := (Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ F)) (.up ℤ)).hom ≫
      NatTrans.mapHomologicalComplex adj.counit (.up ℤ) ≫
        (Functor.mapHomologicalComplexIdIso D (.up ℤ)).hom
    left_triangle := by
      ext K n
      simp
    right_triangle := by
      ext K n
      simp }

private def derivedAdj
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [HasDerivedCategory.{w} C] [HasDerivedCategory.{w'} D] (adj : F ⊣ G) :
    F.mapDerivedCategory ⊣ G.mapDerivedCategory := by
  let : CatCommSq (F.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      F.mapDerivedCategory := ⟨F.mapDerivedCategoryFactors.symm⟩
  let : CatCommSq (G.mapHomologicalComplex (.up ℤ)) DerivedCategory.Q DerivedCategory.Q
      G.mapDerivedCategory := ⟨G.mapDerivedCategoryFactors.symm⟩
  exact (complexAdj adj).localization DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (.up ℤ)) F.mapDerivedCategory
    G.mapDerivedCategory

/-- The equivalence on morphisms induced by a fully faithful functor acts as the functor.
This is definitional, but only at default transparency, so it is recorded as a rewrite rule
for the `simp only` calls below. -/
private lemma fullyFaithful_homEquiv_apply {A E : Type*} [Category A] [Category E]
    {S : A ⥤ E} (hS : S.FullyFaithful) {a b : A} (f : a ⟶ b) :
    hS.homEquiv f = S.map f := rfl

private lemma isIso_of_precomp_fullyFaithful
    {A E : Type*} [Category A] [Category E] (S : A ⥤ E) [S.Full] [S.Faithful]
    {a b : A} {k : E} (d : k ⟶ S.obj a) (e : k ≅ S.obj b)
    (h : ∀ y : A, Function.Bijective (fun f : a ⟶ y ↦ d ≫ S.map f)) : IsIso d := by
  obtain ⟨g, hg⟩ := (h b).surjective e.hom
  change d ≫ S.map g = e.hom at hg
  let r := S.map g ≫ e.inv
  have hdr : d ≫ r = 𝟙 k := by simp [r, reassoc_of% hg]
  have hrd : r ≫ d = 𝟙 (S.obj a) := by
    have hh := (h a).injective (a₁ := S.preimage (r ≫ d)) (a₂ := 𝟙 a) (by
      rw [S.map_preimage, S.map_id, ← Category.assoc, hdr]
      simp)
    simpa only [S.map_preimage, S.map_id] using congrArg S.map hh
  exact ⟨⟨r, hdr, hrd⟩⟩

attribute [local instance] HasDerivedCategory.standard in
private lemma comparison_derived_adjunct_isIso
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (adj : F ⊣ G) (A : D) (B : C) (c : B ⟶ G.obj A)
    (hzero : ∀ Y : D, Function.Bijective (fun f : A ⟶ Y ↦ c ≫ G.map f)) :
    IsIso (((derivedAdj adj).homEquiv _ _).symm
      ((DerivedCategory.singleFunctor C 0).map c ≫
        (G.mapDerivedCategorySingleFunctor 0).inv.app A)) := by
  let SC := DerivedCategory.singleFunctor C 0
  let SD := DerivedCategory.singleFunctor D 0
  let da := derivedAdj adj
  let d := (da.homEquiv _ _).symm (SC.map c ≫ (G.mapDerivedCategorySingleFunctor 0).inv.app A)
  apply isIso_of_precomp_fullyFaithful SD d ((F.mapDerivedCategorySingleFunctor 0).app B)
  intro Y
  let e : (B ⟶ G.obj Y) ≃ (F.mapDerivedCategory.obj (SC.obj B) ⟶ SD.obj Y) :=
    (Functor.FullyFaithful.ofFullyFaithful SC).homEquiv.trans
      (((Iso.refl (SC.obj B)).homCongr ((G.mapDerivedCategorySingleFunctor 0).app Y).symm).trans
        (da.homEquiv _ _).symm)
  have he (f : A ⟶ Y) : d ≫ SD.map f = e (c ≫ G.map f) := by
    apply (da.homEquiv _ _).injective
    rw [da.homEquiv_naturality_right, Equiv.apply_symm_apply]
    dsimp [e]
    rw [Equiv.apply_symm_apply]
    simp only [Iso.homCongr, Iso.refl_inv, Category.id_comp, fullyFaithful_homEquiv_apply,
      SC.map_comp, Equiv.coe_fn_mk, Category.assoc]
    change SC.map c ≫ (G.mapDerivedCategorySingleFunctor 0).inv.app A ≫
      G.mapDerivedCategory.map (SD.map f) =
      SC.map c ≫ SC.map (G.map f) ≫ (G.mapDerivedCategorySingleFunctor 0).inv.app Y
    exact congrArg (SC.map c ≫ ·) ((G.mapDerivedCategorySingleFunctor 0).inv.naturality f).symm
  rw [show (fun f : A ⟶ Y ↦ d ≫ SD.map f) = e ∘ (fun f ↦ c ≫ G.map f) from funext he]
  exact e.bijective.comp (hzero Y)

attribute [local instance] HasDerivedCategory.standard in
private lemma extComparison_bijective
    [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [HasExt.{w} C] [HasExt.{w'} D]
    (adj : F ⊣ G) (A : D) (B : C) (c : B ⟶ G.obj A)
    (hzero : ∀ Y : D, Function.Bijective (fun f : A ⟶ Y ↦ c ≫ G.map f))
    (Y : D) (p : ℕ) : Function.Bijective
      (fun x : Abelian.Ext.{w'} A Y p ↦
        ((Abelian.Ext.mk₀ c).comp (x.mapExactFunctor G) (zero_add p) :
          Abelian.Ext.{w} B (G.obj Y) p)) := by
  let SC := DerivedCategory.singleFunctor C 0
  let SD := DerivedCategory.singleFunctor D 0
  let da := derivedAdj adj
  let d := (da.homEquiv _ _).symm (SC.map c ≫ (G.mapDerivedCategorySingleFunctor 0).inv.app A)
  have : IsIso d := comparison_derived_adjunct_isIso adj A B c hzero
  let t := (G.mapDerivedCategory.commShiftIso (p : ℤ)).app (SD.obj Y) ≪≫
    (shiftFunctor _ (p : ℤ)).mapIso ((G.mapDerivedCategorySingleFunctor 0).app Y)
  let e : Abelian.Ext.{w'} A Y p ≃ Abelian.Ext.{w} B (G.obj Y) p :=
    Abelian.Ext.homEquiv.trans (((asIso d).symm.homCongr (Iso.refl _)).trans
      ((da.homEquiv _ _).trans (((Iso.refl _).homCongr t).trans Abelian.Ext.homEquiv.symm)))
  have he (x : Abelian.Ext.{w'} A Y p) :
      e x = (Abelian.Ext.mk₀ c).comp (x.mapExactFunctor G) (zero_add p) := by
    apply Abelian.Ext.homEquiv.injective
    dsimp [e, Iso.homCongr]
    rw [Equiv.apply_symm_apply]
    simp only [Category.comp_id]
    rw [da.homEquiv_naturality_right]
    simp only [d, Equiv.apply_symm_apply]
    change 𝟙 _ ≫ ((SC.map c ≫ (G.mapDerivedCategorySingleFunctor 0).inv.app A) ≫
      G.mapDerivedCategory.map x.hom) ≫ t.hom = _
    change _ = ((Abelian.Ext.mk₀ c).comp (x.mapExactFunctor G) (zero_add p)).hom
    rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp,
      Abelian.Ext.mapExactFunctor_hom]
    simp [t, SC, SD, ShiftedHom.map, Category.assoc]
  exact (show (fun x ↦ (Abelian.Ext.mk₀ c).comp (x.mapExactFunctor G) (zero_add p)) = e from
    funext (fun x ↦ (he x).symm)) ▸ e.bijective

end ExtOfAnAdjunction

section Reflector
variable {X Z : TopCat.{u}}
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}]
  (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i)
private def closedReflector : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w} ⥤
    Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w} :=
  sheafToPresheaf _ _ ⋙ killFunctor (complementOpen i hi) ⋙ presheafToSheaf _ _

private def closedReflectorUnit : 𝟭 (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) ⟶
    closedReflector i hi where
  app F := ⟨killπ (complementOpen i hi) F.obj ≫
    toSheafify _ (killPresheaf (complementOpen i hi) F.obj)⟩
  naturality {F G} f := by
    apply Sheaf.hom_ext
    change f.hom ≫ (killπ.{u,w} (complementOpen i hi) G.obj ≫
      toSheafify (Opens.grothendieckTopology X) (killPresheaf (complementOpen i hi) G.obj)) =
      (killπ.{u,w} (complementOpen i hi) F.obj ≫
        toSheafify (Opens.grothendieckTopology X) (killPresheaf (complementOpen i hi) F.obj)) ≫
          sheafifyMap (Opens.grothendieckTopology X) (killMapNat (complementOpen i hi) f.hom)
    rw [Category.assoc, ← toSheafify_naturality]
    simpa only [Category.assoc] using
      congrArg (· ≫ toSheafify (Opens.grothendieckTopology X)
        (killPresheaf (complementOpen i hi) G.obj))
        (killπ_naturality (complementOpen i hi) f.hom).symm

omit [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private lemma closedReflectorUnit_epi
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) :
    Epi ((closedReflectorUnit i hi).app F) := by
  constructor
  intro H f g h
  apply ((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{w}).homEquiv
    _ H).injective
  apply (cancel_epi (killπ (complementOpen i hi) F.obj)).mp
  exact congrArg (fun k : F ⟶ H ↦ k.hom) h

omit [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private lemma closedReflector_supported
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) (V : Opens X)
    (hV : (Opens.map i).obj V = ⊥) :
    IsZero (((closedReflector i hi).obj F).obj.obj (op V)) := by
  apply sheafification_isZero
  intro W g
  apply killObj_zero
  rintro x hx ⟨z, rfl⟩
  have hz : z ∈ (Opens.map i).obj V := g.le hx
  rw [hV] at hz
  exact hz

omit [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private lemma closedReflector_preservesFiniteLimits :
    PreservesFiniteLimits (closedReflector i hi) := by
  have : PreservesLimitsOfSize.{0,0} (killFunctor.{u,w} (complementOpen i hi)) :=
    killPreservesLimits _
  have : PreservesFiniteLimits (killFunctor.{u,w} (complementOpen i hi)) :=
    PreservesLimitsOfSize.preservesFiniteLimits _
  have : PreservesFiniteLimits (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) :=
    HasSheafify.isLeftExact
  exact comp_preservesFiniteLimits
    (sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) _

private def closedPushforwardFullyFaithful : (closedPushforward.{u,w} i).FullyFaithful := by
  have hcounitApp (V : Opens Z) : IsIso (hi.isInducing.adjunction.counit.app V) :=
    ⟨⟨eqToHom (hi.isInducing.map_functorObj V).symm, Subsingleton.elim _ _,
      Subsingleton.elim _ _⟩⟩
  have : IsIso hi.isInducing.adjunction.counit := NatIso.isIso_of_isIso_app _
  have ff := Adjunction.fullyFaithfulROfIsIsoCounit hi.isInducing.adjunction
  have := ff.full
  have := ff.faithful
  let a := Adjunction.whiskerLeft AddCommGrpCat.{w} hi.isInducing.adjunction.op
  have hunit : IsIso a.unit := by
    have (P : (Opens Z)ᵒᵖ ⥤ AddCommGrpCat.{w}) : IsIso (a.unit.app P) := by
      have (V : (Opens Z)ᵒᵖ) : IsIso ((a.unit.app P).app V) := by
        change IsIso (P.map (hi.isInducing.adjunction.op.unit.app V))
        infer_instance
      exact NatIso.isIso_of_isIso_app _
    exact NatIso.isIso_of_isIso_app _
  have ffp : (TopCat.Presheaf.pushforward AddCommGrpCat.{w} i).FullyFaithful :=
    Adjunction.fullyFaithfulLOfIsIsoUnit a
  have hcomp : (closedPushforward.{u,w} i ⋙ sheafToPresheaf _ _).FullyFaithful :=
    (fullyFaithfulSheafToPresheaf _ _).comp ffp
  exact Functor.FullyFaithful.ofCompFaithful hcomp

private def reflectedObject (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) :
    Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w} :=
  realization i hi ((closedReflector i hi).obj F) (closedReflector_supported i hi F)

private def reflectedObjectIso (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) :
    (closedPushforward i).obj (reflectedObject i hi F) ≅ (closedReflector i hi).obj F :=
  realizationPushforwardIso i hi ((closedReflector i hi).obj F) (closedReflector_supported i hi F)

omit [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private def killHomEquiv
    (F : X.Presheaf AddCommGrpCat.{w})
    (G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w}) :
    (killPresheaf (complementOpen i hi) F ⟶ ((closedPushforward i).obj G).obj) ≃
      (F ⟶ ((closedPushforward i).obj G).obj) where
  toFun f := killπ _ F ≫ f
  invFun f := killLift _ (closedPushforward_supported i hi G) f
  left_inv _ := (cancel_epi (killπ _ F)).mp (killLift_fac _ _ _)
  right_inv _ := killLift_fac _ _ _

private def reflectedHomEquiv
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w}) :
    (reflectedObject i hi F ⟶ G) ≃ (F ⟶ (closedPushforward i).obj G) :=
  (closedPushforwardFullyFaithful i hi).homEquiv.trans
    (((reflectedObjectIso i hi F).homCongr (Iso.refl _)).trans
      (((sheafificationAdjunction (Opens.grothendieckTopology X) AddCommGrpCat.{w}).homEquiv
        _ _).trans ((killHomEquiv i hi F.obj G).trans
          { toFun := fun f ↦ ⟨f⟩, invFun := fun f ↦ f.hom, left_inv := fun _ ↦ rfl,
            right_inv := fun _ ↦ rfl })))

omit [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private lemma reflectedHomEquiv_apply
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (G : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w})
    (f : reflectedObject i hi F ⟶ G) :
    reflectedHomEquiv i hi F G f = (closedReflectorUnit i hi).app F ≫
      (reflectedObjectIso i hi F).inv ≫ (closedPushforward i).map f := by
  apply Sheaf.hom_ext
  rfl

omit [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private lemma reflectedHomEquiv_naturality
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w})
    (G H : Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w})
    (g : G ⟶ H) (f : reflectedObject i hi F ⟶ G) :
    reflectedHomEquiv i hi F H (f ≫ g) =
      reflectedHomEquiv i hi F G f ≫ (closedPushforward i).map g := by
  simp only [reflectedHomEquiv_apply, Functor.map_comp, Category.assoc]

private def closedPullback := Adjunction.leftAdjointOfEquiv
  (reflectedHomEquiv i hi) (reflectedHomEquiv_naturality i hi)

-- The values of `closedPullback i hi` have to unfold to `reflectedObject i hi F`.
attribute [local implicit_reducible] closedPullback
private def closedAdjunction : closedPullback i hi ⊣ closedPushforward.{u,w} i :=
  Adjunction.adjunctionOfEquivLeft (reflectedHomEquiv i hi) (reflectedHomEquiv_naturality i hi)

omit [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private lemma closedAdjunction_unit
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}) :
    (closedAdjunction i hi).unit.app F = (closedReflectorUnit i hi).app F ≫
      (reflectedObjectIso i hi F).inv := by
  change reflectedHomEquiv i hi F _ (𝟙 _) = _
  rw [reflectedHomEquiv_apply, CategoryTheory.Functor.map_id, Category.comp_id]

private def closedPullbackPushforwardIso :
    closedPullback i hi ⋙ closedPushforward i ≅ closedReflector i hi :=
  NatIso.ofComponents (reflectedObjectIso i hi) (by
    intro F H f
    have := closedReflectorUnit_epi i hi F
    have : Epi ((closedAdjunction i hi).unit.app F) := by
      rw [closedAdjunction_unit]
      infer_instance
    apply (cancel_epi ((closedAdjunction i hi).unit.app F)).mp
    rw [closedAdjunction_unit]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    have hn := (closedAdjunction i hi).unit.naturality f
    rw [closedAdjunction_unit, closedAdjunction_unit] at hn
    have hh := congrArg (fun k ↦ k ≫ (reflectedObjectIso i hi H).hom) hn
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id] at hh
    rw [← hh]
    exact (closedReflectorUnit i hi).naturality f)

omit [HasSheafify (Opens.grothendieckTopology Z) AddCommGrpCat.{w}] in
private lemma closedPullback_preservesFiniteLimits :
    PreservesFiniteLimits (closedPullback.{u,w} i hi) := by
  have := (closedPushforwardFullyFaithful.{u,w} i hi).full
  have := (closedPushforwardFullyFaithful.{u,w} i hi).faithful
  have := closedReflector_preservesFiniteLimits.{u,w} i hi
  have : PreservesFiniteLimits (closedPullback i hi ⋙ closedPushforward i) :=
    preservesFiniteLimits_of_natIso (closedPullbackPushforwardIso i hi).symm
  have : ReflectsFiniteLimits (closedPushforward i) :=
    ReflectsLimitsOfSize.reflectsFiniteLimits.{0, 0} _
  exact preservesFiniteLimits_of_reflects_of_preserves (closedPullback i hi) (closedPushforward i)
end Reflector

omit hExtZ hExtX hSheafZ in
private lemma preservesFiniteLimits_abelianSheafPushforward (i : Z ⟶ X) :
    PreservesFiniteLimits (abelianSheafPushforward.{u, w} i) := by
  let T := abelianSheafPushforward.{u, w} i
  let U := sheafToPresheaf (Opens.grothendieckTopology X) AddCommGrpCat.{w}
  have : PreservesFiniteLimits (T ⋙ U) := preservesFiniteLimits_of_natIso
    ((Opens.map i).sheafPushforwardContinuousCompSheafToPresheafIso AddCommGrpCat.{w}
      (Opens.grothendieckTopology X) (Opens.grothendieckTopology Z)).symm
  exact preservesFiniteLimits_of_reflects_of_preserves T U

/-- Let `adjZ : LZ ⊣ P ⋙ RX` and `adjX : LX ⊣ RX` be adjunctions and `c : LX a ⟶ P (LZ a)` the
morphism whose adjunct is the unit of `adjZ` at `a`. Composition with `c` is a bijection from the
morphisms `LZ a ⟶ F` to the morphisms `LX a ⟶ P F`. -/
private lemma bijective_comp_map_of_adjunctions
    {E : Type*} [Category E] {A' : Type*} [Category A'] {B' : Type*} [Category B']
    {LZ : E ⥤ A'} {P : A' ⥤ B'} {RX : B' ⥤ E} {LX : E ⥤ B'}
    (adjZ : LZ ⊣ P ⋙ RX) (adjX : LX ⊣ RX) (a : E) (F : A')
    (c : LX.obj a ⟶ P.obj (LZ.obj a))
    (hc : adjX.homEquiv a (P.obj (LZ.obj a)) c = adjZ.unit.app a) :
    Function.Bijective (fun f : LZ.obj a ⟶ F ↦ c ≫ P.map f) := by
  have he : (fun f : LZ.obj a ⟶ F ↦ c ≫ P.map f) =
      ⇑((adjZ.homEquiv a F).trans (adjX.homEquiv a (P.obj F)).symm) := by
    funext f
    apply (adjX.homEquiv a (P.obj F)).injective
    rw [adjX.homEquiv_naturality_right, hc, Equiv.trans_apply, Equiv.apply_symm_apply,
      adjZ.homEquiv_unit, Functor.comp_map]
  rw [he]
  exact Equiv.bijective _

omit hExtZ hExtX in
private lemma constantSheafPushforwardHom_comp_bijective (i : Z ⟶ X) (A : AddCommGrpCat.{w})
    (F : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w}) :
    Function.Bijective (fun f : (constantSheaf (Opens.grothendieckTopology Z)
      AddCommGrpCat.{w}).obj A ⟶ F ↦
      constantSheafPushforwardHom.{u,w} i A ≫ (abelianSheafPushforward.{u,w} i).map f) := by
  exact bijective_comp_map_of_adjunctions
    (show constantSheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w} ⊣
        abelianSheafPushforward.{u, w} i ⋙
          (sheafSections (Opens.grothendieckTopology X) AddCommGrpCat.{w}).obj (op ⊤) from
      constantSheafAdj (Opens.grothendieckTopology Z) AddCommGrpCat.{w}
        (isTerminalTop : IsTerminal (⊤ : Opens Z)))
    (constantSheafAdj (Opens.grothendieckTopology X) AddCommGrpCat.{w}
      (isTerminalTop : IsTerminal (⊤ : Opens X))) A F _ (Equiv.apply_symm_apply _ _)

/-- The direct image along a closed embedding is exact, and the comparison
`H^p(Z, F) ⟶ H^p(X, i_* F)` is an isomorphism in every degree. -/
@[stacks 02UV "the canonical comparison is invertible"]
public theorem hasCohomologyPushforwardIso_of_isClosedEmbedding
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i) :
    HasCohomologyPushforwardIso (hExtZ := hExtZ) (hExtX := hExtX) i := by
  have := preservesFiniteLimits_abelianSheafPushforward i
  have := closedPushforward_preservesFiniteColimits i hi
  have := closedPullback_preservesFiniteLimits.{u,w} i hi
  have := (closedAdjunction.{u,w} i hi).isLeftAdjoint
  have : PreservesFiniteColimits (closedPullback.{u,w} i hi) := inferInstance
  have : (closedPullback.{u,w} i hi).Additive :=
    CategoryTheory.Functor.additive_of_preserves_binary_products _
  refine ⟨inferInstance, inferInstance, fun p ↦ ?_⟩
  have (F : CategoryTheory.Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{w}) :
      IsIso ((cohomologyPushforwardComparison (hExtZ := hExtZ) (hExtX := hExtX) i p).app F) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr <| extComparison_bijective (closedAdjunction i hi)
      _ _ (constantSheafPushforwardHom i (AddCommGrpCat.of (ULift.{w} ℤ)))
      (constantSheafPushforwardHom_comp_bijective i _) F p
  exact NatIso.isIso_of_isIso_app _

/-- For a closed embedding `i : Z ⟶ X` the cohomology of an abelian sheaf on `Z` is the cohomology
of its direct image on `X`, naturally in the sheaf ([Stacks, Tag 02UV]). -/
@[stacks 02UV]
public noncomputable def cohomologyPushforwardIso
    [hExtZ : HasExt.{w'} (Z.Sheaf AddCommGrpCat.{w})]
    [hExtX : HasExt.{w'} (X.Sheaf AddCommGrpCat.{w})]
    (i : Z ⟶ X) (hi : Topology.IsClosedEmbedding i) (p : ℕ) :
    (@CategoryTheory.Sheaf.functorH _ _ (Opens.grothendieckTopology Z)
      hSheafZ hExtZ p :
      Z.Sheaf AddCommGrpCat.{w} ⥤ AddCommGrpCat.{w'}) ≅
      TopCat.Sheaf.pushforward AddCommGrpCat.{w} i ⋙
        (@CategoryTheory.Sheaf.functorH _ _ (Opens.grothendieckTopology X)
          hSheafX hExtX p :
          X.Sheaf AddCommGrpCat.{w} ⥤
            AddCommGrpCat.{w'}) := by
  let h := hasCohomologyPushforwardIso_of_isClosedEmbedding
    (hExtZ := hExtZ) (hExtX := hExtX) i hi
  let := h.preservesFiniteLimits
  let := h.preservesFiniteColimits
  exact @asIso _ _ _ _
    (cohomologyPushforwardComparison (hExtZ := hExtZ) (hExtX := hExtX) i p) (h.isIso p)

end DCAG.ClosedImmersion

end
