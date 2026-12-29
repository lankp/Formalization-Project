/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/MittagLeffler/Projective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.MittagLeffler.Criteria
public import Preliminaries.CommutativeAlgebra.Module.DirectLimit.Countable
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Defs
public import Preliminaries.CommutativeAlgebra.MittagLeffler.InverseSystem
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Descent

/-!
# Countably generated flat Mittag-Leffler modules

## Main results

* `Module.Flat.projective_of_isMittagLeffler_of_countablyGenerated`: a flat, countably generated
  Mittag-Leffler module is projective.

## References

* [Stacks Project, Tag 059X](https://stacks.math.columbia.edu/tag/059X)
-/

@[expose] public section

universe u v

open CategoryTheory Limits

namespace DCAG.MittagLeffler.FlatIsProjective

open DCAG.MittagLeffler.PresentingSystem

variable {R : Type u} [CommRing R] [Small.{v} R] {M : Type v} [AddCommGroup M] [Module R M]

attribute [local simp] freeProj_single

private theorem freeProj_surjective : Function.Surjective (freeProj R M) := fun x ↦
  ⟨Finsupp.single x ((Shrink.linearEquiv R R).symm 1), by simp⟩

section System

variable (R M)

-- The index set of the presenting system is a product of preorders; its category structure must
-- be the one coming from that preorder, not the product of the two categories.
attribute [-instance] CategoryTheory.uniformProd CategoryTheory.prod' CategoryTheory.prod

attribute [local simp] trans_mk

private theorem directedSystem_trans :
    DirectedSystem (sys R M) fun i j h ↦ (trans R M i j h : _ → _) where
  map_self i x := by
    obtain ⟨y, rfl⟩ := (rels R M i).mkQ_surjective x
    exact congrArg _ (Subtype.ext rfl)
  map_map {i j k} hij hjk x := by
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
    exact congrArg _ (Subtype.ext rfl)

attribute [local simp] toM_mk

/-- Every `R`-module is the colimit of a directed system of finitely presented `R`-modules. -/
private theorem exists_isColimit_finitePresentation_system :
    ∃ (J : Type v) (_ : Preorder J) (_ : IsDirectedOrder J) (_ : Nonempty J)
      (F : J ⥤ ModuleCat.{v} R) (_ : ∀ i, Module.FinitePresentation R (F.obj i))
      (ι : F ⟶ (Functor.const J).obj (ModuleCat.of R M)),
      Nonempty (IsColimit (Cocone.mk (ModuleCat.of R M) ι)) := by
  classical
  have : DecidableEq (Idx R M) := Classical.decEq _
  have := directedSystem_trans R M
  have key : ∀ ψ : Module.DirectLimit (sys R M) (trans R M) →ₗ[R] M,
      (∀ z, ψ z = 0 → z = 0) → Function.Injective ψ := fun ψ h a b hab ↦
    eq_of_sub_eq_zero <| h (a - b) <| by rw [map_sub, hab, sub_self]
  set φ : Module.DirectLimit (sys R M) (trans R M) →ₗ[R] M :=
    Module.DirectLimit.lift R (Idx R M) (sys R M) (trans R M) (toM R M)
      (toM_trans R M) with hφ
  have hsurj : Function.Surjective φ := by
    intro x
    refine ⟨Module.DirectLimit.of R _ _ _ (({x} : Finset M), (∅ : Finset (M →₀ Shrink.{v} R)))
      (Submodule.Quotient.mk ⟨Finsupp.single x ((Shrink.linearEquiv R R).symm 1),
        Finsupp.single_mem_supported R _ (by simp)⟩), ?_⟩
    rw [hφ, Module.DirectLimit.lift_of, toM_mk]
    simp
  have hzero : ∀ z : Module.DirectLimit (sys R M) (trans R M), φ z = 0 → z = 0 := by
    intro z hz
    obtain ⟨i, w, rfl⟩ := Module.DirectLimit.exists_of z
    obtain ⟨y, rfl⟩ := (rels R M i).mkQ_surjective w
    rw [Submodule.mkQ_apply] at hz ⊢
    rw [hφ, Module.DirectLimit.lift_of] at hz
    set j : Idx R M := (i.1, insert (↑y : M →₀ Shrink.{v} R) i.2)
    have hij : i ≤ j := ⟨le_rfl, Finset.subset_insert _ _⟩
    have hzz : trans R M i j hij (Submodule.Quotient.mk y) = 0 := by
      rw [trans_mk]
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.subset_span ⟨Finset.mem_insert_self _ _, hz⟩)
    rw [← Module.DirectLimit.of_f (hij := hij), hzz, map_zero]
  refine ⟨Idx R M, inferInstance, ⟨fun a b ↦ ⟨(a.1 ∪ b.1, a.2 ∪ b.2),
      ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
      ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩⟩, inferInstance,
    ModuleCat.directLimitDiagram (sys R M) (trans R M),
    fun i ↦ DCAG.MittagLeffler.FlatDescent.finitePresentation_sys R M i,
    { app := fun i ↦ ModuleCat.ofHom (toM R M i)
      naturality := fun i j h ↦ by
        ext y
        exact toM_trans R M i j h.le y }, ⟨?_⟩⟩
  refine IsColimit.ofIsoColimit (ModuleCat.directLimitIsColimit (sys R M) (trans R M))
    (Cocone.ext (LinearEquiv.toModuleIso (LinearEquiv.ofBijective φ ⟨key φ hzero, hsurj⟩)) ?_)
  intro i
  ext y
  exact Module.DirectLimit.lift_of (f := trans R M) (g := toM R M)
    (Hg := toM_trans R M) (x := y)

end System

section Engine

variable {J : Type v} [Preorder J] (F : J ⥤ ModuleCat.{v} R) (X : Type v) [AddCommGroup X]
  [Module R X]

omit [Small.{v} R]

/-- The transition maps of the `X`-valued dual of a directed system `F` of `R`-modules: the map
attached to `i ≤ j` is precomposition with `F.map`, `Hom_R(F j, X) → Hom_R(F i, X)`. -/
private noncomputable def dualTrans ⦃i j : J⦄ (h : i ≤ j) :
    (F.obj j →ₗ[R] X) →+ (F.obj i →ₗ[R] X) :=
  (LinearMap.lcomp R X (F.map (homOfLE h)).hom).toAddMonoidHom

private theorem dualTrans_apply ⦃i j : J⦄ (h : i ≤ j) (u : F.obj j →ₗ[R] X) :
    dualTrans F X h u = u ∘ₗ (F.map (homOfLE h)).hom := rfl

private theorem dualTrans_trans ⦃i j k : J⦄ (hij : i ≤ j) (hjk : j ≤ k) (u : F.obj k →ₗ[R] X) :
    dualTrans F X hij (dualTrans F X hjk u) = dualTrans F X (hij.trans hjk) u := by
  ext x
  simp [dualTrans_apply, ← ModuleCat.comp_apply, ← F.map_comp, homOfLE_comp]

private theorem inverseSystem_dualTrans :
    InverseSystem fun ⦃i j : J⦄ (h : i ≤ j) ↦ (dualTrans F X h : _ → _) where
  map_self i u := by
    ext x
    simp [dualTrans_apply]
  map_map _ _ _ hkj hji u := dualTrans_trans F X hkj hji u

private theorem range_dualTrans ⦃i j : J⦄ (h : i ≤ j) :
    Set.range (dualTrans F X h) = ModuleCat.Hom.hom ''
      Set.range ((F.op ⋙ yoneda.obj (ModuleCat.of R X)).map (homOfLE h).op) := by
  ext u
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨ModuleCat.ofHom t, rfl⟩, rfl⟩
  · rintro ⟨t, ⟨w, rfl⟩, rfl⟩
    exact ⟨w.hom, rfl⟩

/-- The Mittag-Leffler condition on the dual system `Hom_R(F i, X)`, in the elementwise form
Stacks 0598 asks for, from the categorical form of Stacks 059A. -/
private theorem isMittagLefflerSystem_dualTrans
    (hF : (F.op ⋙ yoneda.obj (ModuleCat.of R X)).IsMittagLeffler) :
    IsMittagLefflerSystem (fun i ↦ F.obj i →ₗ[R] X) (dualTrans F X) := by
  intro i
  obtain ⟨jo, w, hw⟩ := hF (Opposite.op i)
  refine ⟨jo.unop, w.unop.le, fun {k} hjk ↦ Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨dualTrans F X hjk t, dualTrans_trans F X _ hjk t⟩
  · rw [range_dualTrans, range_dualTrans]
    exact Set.image_mono (hw (homOfLE (w.unop.le.trans hjk)).op)

variable {X} {Y : Type v} [AddCommGroup Y] [Module R Y]

/-- Postcomposition with `t : X → Y`, as a morphism from the `X`-valued dual system of `F` to its
`Y`-valued one. -/
private noncomputable def dualMor (t : X →ₗ[R] Y) ⦃i : J⦄ :
    (F.obj i →ₗ[R] X) →+ (F.obj i →ₗ[R] Y) :=
  (LinearMap.compRight R t).toAddMonoidHom

private theorem dualMor_apply (t : X →ₗ[R] Y) ⦃i : J⦄ (u : F.obj i →ₗ[R] X) :
    dualMor F t u = t ∘ₗ u := rfl

private theorem isInverseSystemMorphism_dualMor (t : X →ₗ[R] Y) :
    IsInverseSystemMorphism _ (dualTrans F X) _ (dualTrans F Y) (dualMor F t) := by
  intro i j h
  ext u x
  rfl

private theorem injective_dualMor {t : X →ₗ[R] Y} (ht : Function.Injective t) (i : J) :
    Function.Injective (dualMor F t (i := i)) := by
  intro u u' huu'
  ext x
  exact ht (LinearMap.congr_fun huu' x)

/-- Dualizing a surjection `p : L → N` onto a flat module against a directed system of finitely
presented modules gives a short exact sequence of inverse systems. Surjectivity of
`Hom_R(F i, L) → Hom_R(F i, N)` is where flatness enters: a map from a finitely presented module
to a flat module factors through a finite free module, which lifts along `p`. -/
private theorem isExactSeq_dual {L N : Type v} [AddCommGroup L] [Module R L] [AddCommGroup N]
    [Module R N] [Module.Flat R N] [∀ i, Module.FinitePresentation R (F.obj i)]
    {p : L →ₗ[R] N} (hp : Function.Surjective p) :
    IsExactSeq (φ := dualTrans F ↥(LinearMap.ker p)) (ψ := dualTrans F L)
      (χ := dualTrans F N) (dualMor F (LinearMap.ker p).subtype) (dualMor F p) where
  hf_mor := isInverseSystemMorphism_dualMor F _
  hg_mor := isInverseSystemMorphism_dualMor F _
  hf_inj i := injective_dualMor F Subtype.val_injective i
  h_exact i := by
    ext v
    simp only [AddMonoidHom.mem_range, AddMonoidHom.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      ext x
      simp [dualMor_apply]
    · intro hv
      refine ⟨LinearMap.codRestrict _ v fun x ↦ ?_, rfl⟩
      simpa [dualMor_apply] using LinearMap.congr_fun hv x
  hg_surj := fun i w ↦ by
    obtain ⟨k, h₂, h₃, hw⟩ := Module.Flat.exists_factorization_of_finitePresentation w
    obtain ⟨t, ht⟩ := Module.projective_lifting_property p h₃ hp
    exact ⟨t ∘ₗ h₂, by rw [dualMor_apply, ← LinearMap.comp_assoc, ht, hw]⟩

end Engine

/-- The engine of Stacks 059X: if a flat module is the colimit of a Mittag-Leffler system of
finitely presented modules indexed by a countable directed set, it is projective.

Let `p : L → c.pt` be the free cover `freeProj R c.pt` and `K = Ker p`. Dualizing into `K`, `L`
and `c.pt` gives three inverse systems over `J`, `A i = Hom(F.obj i, K)`, `B i = Hom(F.obj i, L)`,
`C i = Hom(F.obj i, c.pt)`, with transition maps precomposition by `F.map`; `IsExactSeq` holds
for postcomposition with `K.subtype` and with `p`, its surjectivity part being exactly
`Module.Flat.exists_factorization_of_finitePresentation` (a map from a finitely presented module to
a flat module factors through a finite free one, which lifts along `p`), and `A` is Mittag-Leffler
by `hMLsys` at `N = K`. So `invLimit_map_surjective` (Stacks 0598) applies, and the canonical
family `(c.ι.app i)` in `lim C` has a preimage in `lim B`: a compatible family `F.obj i → L` whose
`hc.desc` splits `p`. -/
private theorem projective_of_isColimit {J : Type v} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    [Countable J] {F : J ⥤ ModuleCat.{v} R} {c : Cocone F} (hc : IsColimit c)
    (hMLsys : F.IsMittagLefflerSystem) [Module.Flat R (c.pt : Type v)] :
    Module.Projective R (c.pt : Type v) := by
  have := hMLsys.1
  have : Module.Projective R ((c.pt : Type v) →₀ Shrink.{v} R) :=
    Module.Projective.of_equiv (Finsupp.mapRange.linearEquiv (Shrink.linearEquiv R R).symm)
  obtain ⟨p, hp⟩ : ∃ p : ((c.pt : Type v) →₀ Shrink.{v} R) →ₗ[R] (c.pt : Type v),
      Function.Surjective p := ⟨freeProj R (c.pt : Type v), freeProj_surjective⟩
  -- the canonical family `(c.ι.app i)` is an element of `lim_i Hom_R(F i, c.pt)`
  have hγ : (fun i ↦ (c.ι.app i).hom) ∈
      addInvLimit (fun i ↦ F.obj i →ₗ[R] (c.pt : Type v)) (dualTrans F (c.pt : Type v)) := by
    intro i j h
    ext x
    simp [dualTrans_apply]
  -- Stacks 0598 applied to the dual systems of `0 → Ker p → L → c.pt → 0`
  obtain ⟨b, hb⟩ := invLimit_map_surjective
    (inverseSystem_dualTrans F ↥(LinearMap.ker p))
    (inverseSystem_dualTrans F ((c.pt : Type v) →₀ Shrink.{v} R))
    (inverseSystem_dualTrans F (c.pt : Type v)) (isExactSeq_dual F hp)
    (isMittagLefflerSystem_dualTrans F ↥(LinearMap.ker p)
      (hMLsys.2 (ModuleCat.of R ↥(LinearMap.ker p)))) ⟨_, hγ⟩
  have hbi : ∀ i, p ∘ₗ b.1 i = (c.ι.app i).hom := fun i ↦ congrFun (Subtype.ext_iff.mp hb) i
  -- the compatible family `b` is a cocone on `F`, so it factors through the colimit
  have hnat : ∀ ⦃i j : J⦄ (h : i ⟶ j), F.map h ≫ ModuleCat.ofHom (b.1 j) =
      ModuleCat.ofHom (b.1 i) ≫ ((Functor.const J).obj
        (ModuleCat.of R ((c.pt : Type v) →₀ Shrink.{v} R))).map h := by
    intro i j h
    have hcompat : b.1 j ∘ₗ (F.map h).hom = b.1 i := b.property h.le
    exact ModuleCat.hom_ext (by simpa using hcompat)
  obtain ⟨s, hs⟩ : ∃ s : c.pt ⟶ ModuleCat.of R ((c.pt : Type v) →₀ Shrink.{v} R),
      ∀ i, c.ι.app i ≫ s = ModuleCat.ofHom (b.1 i) :=
    ⟨hc.desc (Cocone.mk _ ⟨fun i ↦ ModuleCat.ofHom (b.1 i), hnat⟩), hc.fac _⟩
  have hsplit : s ≫ ModuleCat.ofHom p = 𝟙 c.pt := by
    refine hc.hom_ext fun i ↦ ?_
    rw [← Category.assoc, hs i, Category.comp_id, ← ModuleCat.ofHom_comp, hbi i,
      ModuleCat.ofHom_hom]
  exact Module.Projective.of_split s.hom p (by simpa using congrArg ModuleCat.Hom.hom hsplit)

/-- **Stacks 059X.** A flat, Mittag-Leffler, countably generated module over a commutative ring is
projective. The Mittag-Leffler condition is `IsMittagLeffler` (Definition 059F), with its finitely
presented modules and test modules taken in the universe of `M`; countable generation is
`Module.CountablyGenerated`, the existence of a countable spanning set. -/
@[stacks 059X "Mittag-Leffler is `IsMittagLeffler` (059F) and countable generation is
`Module.CountablyGenerated` (from Tag 0GVD), both cited by name; the companion statements write them
out inline, `isMittagLeffler_def_iff` identifying the two forms. Test data in the universe of `M`,
whence `Small.{v} R`."]
public theorem _root_.Module.Flat.projective_of_isMittagLeffler_of_countablyGenerated
    (R : Type u) [CommRing R] [Small.{v} R] (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Flat R M] (hML : IsMittagLeffler.{u, v, v, v, v} R M)
    (hcg : Module.CountablyGenerated R M) :
    Module.Projective R M := by
  replace hML := (isMittagLeffler_def_iff R M).1 hML
  obtain ⟨J, hpre, hdir, hne, F, hfp, ι, ⟨hc⟩⟩ :=
    exists_isColimit_finitePresentation_system (R := R) (M := M)
  set c : Cocone F := Cocone.mk (ModuleCat.of R M) ι
  -- condition (1) of Stacks 059E, transcribed from `hML`
  have hone : ∀ (P : ModuleCat.{v} R) [Module.FinitePresentation R P] (f : P ⟶ c.pt),
      ∃ (Q : ModuleCat.{v} R) (_ : Module.FinitePresentation R Q) (g : P ⟶ Q),
        ∀ T : ModuleCat.{v} R,
          LinearMap.ker (f.hom.rTensor T) = LinearMap.ker (g.hom.rTensor T) := by
    intro P _ f
    obtain ⟨Q, _, _, _, g, hg⟩ := hML P f.hom
    exact ⟨ModuleCat.of R Q, ‹_›, ModuleCat.ofHom g, fun T ↦ hg T⟩
  -- condition (3): the system factors eventually
  have hfac := ((F.tfae_isMittagLefflerSystem hc).out 1 3).mp hone
  -- Stacks 059W: shrink the index set to a countable directed subset
  obtain ⟨s, hsne, hscount, hsdir, ⟨hc'⟩⟩ :=
    ModuleCat.exists_countable_directedOn_isColimit_whisker hfac hc hcg
  have : Nonempty (↥s) := hsne.to_subtype
  have : Countable (↥s) := hscount.to_subtype
  have : IsDirectedOrder (↥s) := ⟨fun a b ↦ by
    obtain ⟨k, hk, hak, hbk⟩ := hsdir a a.2 b b.2
    exact ⟨⟨k, hk⟩, hak, hbk⟩⟩
  set F' : ↥s ⥤ ModuleCat.{v} R := (Set.mono_coe s).functor ⋙ F
  have : ∀ i, Module.FinitePresentation R (F'.obj i) := fun i ↦ hfp _
  have hMLsys := ((F'.tfae_isMittagLefflerSystem hc').out 1 4).mp hone
  have : Module.Flat R ((c.whisker (Set.mono_coe s).functor).pt : Type v) :=
    ‹Module.Flat R M›
  exact projective_of_isColimit hc' hMLsys

end DCAG.MittagLeffler.FlatIsProjective

end
