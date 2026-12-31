/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/JointlyLocallyInhabited.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.RegularMono
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# Families of sheaves that locally have a section

A family of sheaves of sets on a site locally has a section if each object has a covering by
objects over which a member of the family has a section.

## Main definitions

* `DCAG.Topos.inhabitedSieve`: the sieve of the objects over which a member has a section.
* `DCAG.Topos.JointlyLocallyInhabited`: these sieves cover.
* `DCAG.Topos.inhabitedSheaf`: the subsheaf of the final sheaf that has a section over the objects
  with a covering sieve.

## Main results

* `DCAG.Topos.jointlyLocallyInhabited_inverseImage`: the inverse images along a morphism of topoi
  of a family that locally has a section locally have a section.

## References

* [Stacks Project, Tag 00XA](https://stacks.math.columbia.edu/tag/00XA)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Topos

universe v u v' u' w w'

section Inhabited

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {ι : Type*}

/-- The sieve on `U` of the objects over which a member of the family has a section. -/
def inhabitedSieve (A : ι → Sheaf J (Type w)) (U : C) : Sieve U where
  arrows V _ := ∃ i, Nonempty ((A i).obj.obj (Opposite.op V))
  downward_closed := by
    rintro V W g ⟨i, ⟨x⟩⟩ h
    exact ⟨i, ⟨(A i).obj.map h.op x⟩⟩

/-- A family of sheaves of sets locally has a section if each object has a covering by objects over
which a member of the family has a section. -/
def JointlyLocallyInhabited (A : ι → Sheaf J (Type w)) : Prop :=
  ∀ U : C, inhabitedSieve J A U ∈ J U

/-- If a member of the family has a section over `U`, then the sieve `inhabitedSieve J A U` covers.
-/
theorem inhabitedSieve_mem_of_nonempty {A : ι → Sheaf J (Type w)} {U : C} {i : ι}
    (x : (A i).obj.obj (Opposite.op U)) : inhabitedSieve J A U ∈ J U :=
  J.superset_covering (fun _ h _ ↦ ⟨i, ⟨(A i).obj.map h.op x⟩⟩) (J.top_mem U)

/-- For `g : V ⟶ U` the sieve `inhabitedSieve J A V` is contained in the pullback of `inhabitedSieve
J A U`. -/
theorem inhabitedSieve_le_pullback {A : ι → Sheaf J (Type w)} {U V : C} (g : V ⟶ U) :
    inhabitedSieve J A V ≤ (inhabitedSieve J A U).pullback g :=
  fun _ _ h ↦ h

/-- The final sheaf has exactly one section over each object. -/
private theorem nonempty_unique_terminal_sections (U : Cᵒᵖ) :
    Nonempty (Unique ((⊤_ (Sheaf J (Type w))).obj.obj U)) :=
  ⟨Types.isTerminalEquivUnique _ (terminalIsTerminal.isTerminalObj
    (sheafToPresheaf J (Type w) ⋙ (evaluation Cᵒᵖ (Type w)).obj U))⟩

/-- The final sheaf has at most one section over each object. -/
theorem subsingleton_terminal_sections (U : Cᵒᵖ) :
    Subsingleton ((⊤_ (Sheaf J (Type w))).obj.obj U) := by
  let _ := (nonempty_unique_terminal_sections J U).some
  infer_instance

/-- The final sheaf has a section over each object. -/
theorem nonempty_terminal_sections (U : Cᵒᵖ) :
    Nonempty ((⊤_ (Sheaf J (Type w))).obj.obj U) := by
  let _ := (nonempty_unique_terminal_sections J U).some
  infer_instance

/-- The subpresheaf of the final sheaf that has a section over `U` if `inhabitedSieve J A U` covers.
-/
def inhabitedSubfunctor (A : ι → Sheaf J (Type w)) :
    Subfunctor (⊤_ (Sheaf J (Type w))).obj where
  obj U := {_x | inhabitedSieve J A U.unop ∈ J U.unop}
  map g _ h := J.superset_covering (inhabitedSieve_le_pullback J g.unop)
    (J.pullback_stable g.unop h)

/-- The subpresheaf `inhabitedSubfunctor J A` of the final sheaf is a sheaf. -/
theorem inhabitedSubfunctor_isSheaf (A : ι → Sheaf J (Type w)) :
    Presieve.IsSheaf J (inhabitedSubfunctor J A).toFunctor :=
  (Subfunctor.isSheaf_iff _ ((isSheaf_iff_isSheaf_of_type J _).1
    (⊤_ (Sheaf J (Type w))).property)).2 fun _ _ hs ↦
      J.transitive hs _ fun _ g hg ↦ J.superset_covering (inhabitedSieve_le_pullback J g) hg

/-- The subsheaf of the final sheaf that has a section over `U` if `inhabitedSieve J A U` covers. -/
noncomputable def inhabitedSheaf (A : ι → Sheaf J (Type w)) : Sheaf J (Type w) :=
  ⟨(inhabitedSubfunctor J A).toFunctor,
    (isSheaf_iff_isSheaf_of_type J _).2 (inhabitedSubfunctor_isSheaf J A)⟩

/-- The inclusion of `inhabitedSheaf J A` in the final sheaf. -/
noncomputable def inhabitedSheafι (A : ι → Sheaf J (Type w)) :
    inhabitedSheaf J A ⟶ ⊤_ (Sheaf J (Type w)) :=
  ⟨(inhabitedSubfunctor J A).ι⟩

/-- The inclusion of `inhabitedSheaf J A` in the final sheaf is a monomorphism. -/
instance inhabitedSheafι_mono (A : ι → Sheaf J (Type w)) : Mono (inhabitedSheafι J A) := by
  let _ : ∀ U : Cᵒᵖ, Mono (((sheafToPresheaf J (Type w)).map (inhabitedSheafι J A)).app U) :=
    fun _ ↦ by rw [CategoryTheory.mono_iff_injective]; exact Subtype.val_injective
  exact (sheafToPresheaf J (Type w)).mono_of_mono_map (NatTrans.mono_of_mono_app _)

/-- The sheaf `inhabitedSheaf J A` has at most one section over each object. -/
instance subsingleton_inhabitedSheaf_sections (A : ι → Sheaf J (Type w)) (U : Cᵒᵖ) :
    Subsingleton ((inhabitedSheaf J A).obj.obj U) :=
  ⟨fun _ _ ↦ Subtype.ext ((subsingleton_terminal_sections J U).elim _ _)⟩

/-- The morphism from a member of the family to `inhabitedSheaf J A`. -/
noncomputable def toInhabitedSheaf (A : ι → Sheaf J (Type w)) (i : ι) :
    A i ⟶ inhabitedSheaf J A where
  hom :=
    { app := fun U ↦ ↾(fun p ↦ ⟨(terminal.from (A i)).hom.app U p,
        inhabitedSieve_mem_of_nonempty J p⟩)
      naturality := by intro U V g; ext p; exact Subsingleton.elim _ _ }

end Inhabited

section Transport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {D : Type u'} [Category.{v'} D] {K : GrothendieckTopology D} {ι : Type*}

/-- The direct image of the subsheaf `inhabitedSheaf J B` of the final sheaf has at most one section
over each object. -/
theorem subsingleton_pushforward_inhabitedSheaf_sections
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (B : ι → Sheaf J (Type w)) (W : Dᵒᵖ) :
    Subsingleton ((f.pushforward.obj (inhabitedSheaf J B)).obj.obj W) := by
  have := f.adj.rightAdjoint_preservesLimits
  have : Mono (terminal.from (f.pushforward.obj (inhabitedSheaf J B))) := by
    have h : terminal.from (f.pushforward.obj (inhabitedSheaf J B)) =
        f.pushforward.map (inhabitedSheafι J B) ≫ terminalComparison f.pushforward :=
      terminalIsTerminal.hom_ext _ _
    rw [h]
    infer_instance
  have h : Mono ((sheafToPresheaf K (Type w') ⋙ (evaluation Dᵒᵖ (Type w')).obj W).map
      (terminal.from (f.pushforward.obj (inhabitedSheaf J B)))) := inferInstance
  have : Subsingleton ((sheafToPresheaf K (Type w') ⋙ (evaluation Dᵒᵖ (Type w')).obj W).obj
      (⊤_ (Sheaf K (Type w')))) := subsingleton_terminal_sections K W
  exact ((CategoryTheory.mono_iff_injective _).mp h).subsingleton

/-- If the family `A` locally has a section, then the direct image of the subsheaf of its inverse
images has a section over each object. -/
theorem nonempty_pushforward_inhabitedSheaf_sections
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (A : ι → Sheaf K (Type w')) (hA : JointlyLocallyInhabited K A) (W : Dᵒᵖ) :
    Nonempty ((f.pushforward.obj
      (inhabitedSheaf J (fun i ↦ f.inverseImage.obj (A i)))).obj.obj W) := by
  let B := fun i ↦ f.inverseImage.obj (A i)
  let S := inhabitedSheaf J B
  have hstep : ∀ V : D, (∃ i, Nonempty ((A i).obj.obj (Opposite.op V))) →
      Nonempty ((f.pushforward.obj S).obj.obj (Opposite.op V)) := by
    rintro V ⟨i, ⟨x⟩⟩
    exact ⟨(f.adj.homEquiv (A i) S (toInhabitedSheaf J B i)).hom.app (Opposite.op V) x⟩
  let x : Presieve.FamilyOfElements (f.pushforward.obj S).obj (inhabitedSieve K A W.unop).arrows :=
    fun V _ hg ↦ (hstep V hg).some
  have hx : x.Compatible := fun _ _ Z _ _ _ _ _ _ _ ↦
    (subsingleton_pushforward_inhabitedSheaf_sections f _ (Opposite.op Z)).elim _ _
  exact ⟨((isSheaf_iff_isSheaf_of_type K _).1 (f.pushforward.obj S).property _
    (hA W.unop)).amalgamate x hx⟩

/-- If a family of sheaves of sets locally has a section, then so does the family of its inverse
images along a morphism of topoi. -/
theorem jointlyLocallyInhabited_inverseImage
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (A : ι → Sheaf K (Type w')) (hA : JointlyLocallyInhabited K A) :
    JointlyLocallyInhabited J (fun i ↦ f.inverseImage.obj (A i)) := by
  have := f.preservesFiniteLimits
  let S := inhabitedSheaf J (fun i ↦ f.inverseImage.obj (A i))
  let t : ⊤_ (Sheaf K (Type w')) ⟶ f.pushforward.obj S :=
    ⟨{ app := fun W ↦ ↾fun _ ↦ (nonempty_pushforward_inhabitedSheaf_sections f A hA W).some
       naturality := by
        intro U V g
        ext p
        exact (subsingleton_pushforward_inhabitedSheaf_sections f _ V).elim _ _ }⟩
  let τ : ⊤_ (Sheaf J (Type w)) ⟶ S :=
    inv (terminalComparison f.inverseImage) ≫ (f.adj.homEquiv _ S).symm t
  intro U
  exact (τ.hom.app (Opposite.op U) (nonempty_terminal_sections J (Opposite.op U)).some).2

/-- If a family of sheaves of sets locally has a section, then each object of the source has a
covering by objects over which an inverse image of a member has a section. -/
theorem exists_cover_inverseImage_sections
    (f : MorphismOfTopoi (Sheaf J (Type w)) (Sheaf K (Type w')))
    (A : ι → Sheaf K (Type w')) (hA : JointlyLocallyInhabited K A) (U : C) :
    ∃ T : J.Cover U, ∀ (V : C) (g : V ⟶ U), T g →
      ∃ i, Nonempty ((f.inverseImage.obj (A i)).obj.obj (Opposite.op V)) :=
  ⟨⟨inhabitedSieve J (fun i ↦ f.inverseImage.obj (A i)) U,
    jointlyLocallyInhabited_inverseImage f A hA U⟩, fun _ _ hg ↦ hg⟩

end Transport

end DCAG.Topos
