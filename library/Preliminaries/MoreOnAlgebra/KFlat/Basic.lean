/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.Equalizer
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# K-flat complexes in short exact sequences and tensor products

Let `0 → K₁ → K₂ → K₃ → 0` be a short exact sequence of complexes of modules over a commutative
ring, with `K₃` termwise flat.  If `K₁` and `K₂` are K-flat, so is `K₃`.  The tensor product of
K-flat complexes is K-flat ([stacks 0795]).

## References

* [Stacks Project, Tag 0795](https://stacks.math.columbia.edu/tag/0795)
-/

@[expose] public section

-- Needed for the graded-object defeq `(L ⊗ K).X n = tensorObj L.X K.X n`, on which the
-- `ι_tensorObjDesc` / `tensorObj_ext` rewrites and the cofan-level `rw`s below rely.
set_option backward.isDefEq.respectTransparency false

open CategoryTheory MonoidalCategory Limits

universe u

namespace KFlatTwoOutOfThree

variable {R : Type u} [CommRing R]
variable (L : CochainComplex (ModuleCat.{u} R) ℤ)
variable (S : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ))

/-! ## Auxiliary lemmas -/

/-- A map between coproduct cofans that is given summandwise by `ψ` factors, through the
canonical identifications with `∐`, as `Sigma.map ψ`. -/
theorem cofanMap_eq_sigmaMap {C : Type*} [Category C] {β : Type*} {A B : β → C}
    [Limits.HasCoproduct A] [Limits.HasCoproduct B]
    (c₁ : Limits.Cofan A) (c₂ : Limits.Cofan B) (hc₁ : Limits.IsColimit c₁)
    (hc₂ : Limits.IsColimit c₂) (φ : c₁.pt ⟶ c₂.pt) (ψ : ∀ b, A b ⟶ B b)
    (hcomm : ∀ b, c₁.inj b ≫ φ = ψ b ≫ c₂.inj b) :
    φ = (hc₁.coconePointUniqueUpToIso (Limits.coproductIsCoproduct A)).hom ≫
      Limits.Sigma.map ψ ≫ (hc₂.coconePointUniqueUpToIso (Limits.coproductIsCoproduct B)).inv := by
  refine Limits.Cofan.IsColimit.hom_ext hc₁ _ _ fun b ↦ ?_
  have hinj₁ : c₁.inj b ≫ _ = Limits.Sigma.ι A b :=
    hc₁.comp_coconePointUniqueUpToIso_hom (Limits.coproductIsCoproduct A) ⟨b⟩
  have hinj₂ : c₂.inj b ≫ _ = Limits.Sigma.ι B b :=
    hc₂.comp_coconePointUniqueUpToIso_hom (Limits.coproductIsCoproduct B) ⟨b⟩
  rw [hcomm b, ← Category.assoc, hinj₁, ← Category.assoc, Iso.eq_comp_inv, Category.assoc, hinj₂]
  simp [Limits.Sigma.map]

/-- A map between coproduct cofans that is given summandwise by monomorphisms is itself a
monomorphism. -/
theorem cofanMap_mono {C : Type*} [Category C] {β : Type*} {A B : β → C}
    [Limits.HasCoproduct A] [Limits.HasCoproduct B]
    (c₁ : Limits.Cofan A) (c₂ : Limits.Cofan B) (hc₁ : Limits.IsColimit c₁)
    (hc₂ : Limits.IsColimit c₂) (φ : c₁.pt ⟶ c₂.pt) (ψ : ∀ b, A b ⟶ B b)
    (hsig : Mono (Limits.Sigma.map ψ))
    (hcomm : ∀ b, c₁.inj b ≫ φ = ψ b ≫ c₂.inj b) : Mono φ := by
  rw [cofanMap_eq_sigmaMap c₁ c₂ hc₁ hc₂ φ ψ hcomm]
  exact mono_comp _ _

/-- The family `Lᵖ ⊗ Yᵠ` (over `p + q = n`) whose coproduct is the degree-`n` part of the total
tensor product complex. -/
abbrev tensorObjFamily (X Y : GradedObject ℤ (ModuleCat.{u} R)) (n : ℤ) :
    {p : ℤ × ℤ // p.1 + p.2 = n} → ModuleCat R := fun ⟨⟨p, q⟩, _⟩ ↦ X p ⊗ Y q

/-- The coproduct cofan exhibiting `tensorObj X Y n` as the direct sum `⊕_{p+q=n} Xᵖ ⊗ Yᵠ`. -/
noncomputable def tensorObjCofan (X Y : GradedObject ℤ (ModuleCat.{u} R))
    [X.HasTensor Y] (n : ℤ) : Limits.Cofan (tensorObjFamily X Y n) :=
  Limits.Cofan.mk (GradedObject.Monoidal.tensorObj X Y n)
    (fun ⟨⟨p, q⟩, hpq⟩ ↦ GradedObject.Monoidal.ιTensorObj X Y p q n hpq)

/-- The inclusions of `tensorObjCofan` are the inclusions of the summands `Xᵖ ⊗ Yᵠ`. -/
@[simp] lemma tensorObjCofan_inj (X Y : GradedObject ℤ (ModuleCat.{u} R))
    [X.HasTensor Y] (n p q : ℤ) (hpq : p + q = n) :
    (tensorObjCofan X Y n).inj ⟨(p, q), hpq⟩
      = GradedObject.Monoidal.ιTensorObj X Y p q n hpq := rfl

/-- `tensorObjCofan` is a colimit cofan. -/
noncomputable def tensorObjCofanIsColimit (X Y : GradedObject ℤ (ModuleCat.{u} R))
    [X.HasTensor Y] (n : ℤ) : Limits.IsColimit (tensorObjCofan X Y n) :=
  Limits.Cofan.IsColimit.mk _
    (fun s ↦ GradedObject.Monoidal.tensorObjDesc (fun i₁ i₂ hi ↦ s.inj ⟨(i₁, i₂), hi⟩))
    (fun _ ⟨⟨_, _⟩, _⟩ ↦ by rw [tensorObjCofan_inj, GradedObject.Monoidal.ι_tensorObjDesc])
    (fun s m hm ↦ by
      apply GradedObject.Monoidal.tensorObj_ext
      intro i₁ i₂ hi
      rw [GradedObject.Monoidal.ι_tensorObjDesc]
      have := hm ⟨(i₁, i₂), hi⟩
      rwa [tensorObjCofan_inj] at this)

/-- The summandwise components `Lᵖ ◁ φᵠ` of `L ◁ φ` on the coproduct `⊕_{p+q=n}`. -/
abbrev whiskerFamily {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (φ : X ⟶ Y) (n : ℤ) :
    ∀ b : {p : ℤ × ℤ // p.1 + p.2 = n},
      tensorObjFamily L.X X.X n b ⟶ tensorObjFamily L.X Y.X n b :=
  fun ⟨⟨p, q⟩, _⟩ ↦ (L.X p) ◁ (φ.f q)

/-- `(L ◁ φ).f n` acts on the summand indexed by `b` through `whiskerFamily L φ n b`. -/
theorem inj_comp_whiskerLeft {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (φ : X ⟶ Y) (n : ℤ)
    (b : {p : ℤ × ℤ // p.1 + p.2 = n}) :
    (tensorObjCofan L.X X.X n).inj b ≫ (L ◁ φ).f n
      = whiskerFamily L φ n b ≫ (tensorObjCofan L.X Y.X n).inj b := by
  obtain ⟨⟨p, q⟩, hpq⟩ := b
  rw [tensorObjCofan_inj, tensorObjCofan_inj]
  exact GradedObject.Monoidal.ι_tensorHom (𝟙 L.X) φ.f p q n hpq

/-- Applying `M ⊗ -` to the injection of a short exact sequence of modules keeps it mono, using
flatness of the right-hand term (Stacks Algebra 10.39.12). -/
theorem mono_whiskerLeft_of_flat (M : ModuleCat.{u} R) (T : ShortComplex (ModuleCat.{u} R))
    (hT : T.ShortExact) (hflat : Module.Flat R T.X₃) : Mono (M ◁ T.f) := by
  rw [ModuleCat.MonoidalCategory.whiskerLeft_def, ModuleCat.mono_iff_injective]
  have hf : Function.Injective T.f.hom := (ModuleCat.mono_iff_injective _).mp hT.mono_f
  have hg : Function.Surjective T.g.hom := (ModuleCat.epi_iff_surjective _).mp hT.epi_g
  have hexact : Function.Exact T.f.hom T.g.hom :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact T).mp hT.exact
  have : Module.Flat R T.X₃ := hflat
  exact LinearMap.lTensor_injective_of_exact_of_flat T.g.hom hg T.f.hom hf hexact M

/-- Degreewise monomorphism of the tensored injection `L ⊗ S.f`: assembling the summandwise
monos `Lᵖ ⊗ S.fᵠ` over the coproduct `⊕_{p+q=n}`. See also [EGA, 0 6.1.2], [EGA, 0 6.7.4]. -/
@[ega "IV 2.1.8" "(i)", sga "1 IV 1.1" "(i)", sga "4 XVII 4.1.1" "(ii)"]
theorem tensor_f_mono (hse : S.ShortExact) (hflat : ∀ n : ℤ, Module.Flat R (S.X₃.X n)) (n : ℤ) :
    Mono ((L ◁ S.f).f n) := by
  have : ∀ b, Mono (whiskerFamily L S.f n b) := fun ⟨⟨p, q⟩, _⟩ ↦
    mono_whiskerLeft_of_flat (L.X p)
      (S.map (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q))
      (hse.map_of_exact _) (hflat q)
  exact cofanMap_mono (tensorObjCofan L.X S.X₁.X n) (tensorObjCofan L.X S.X₂.X n)
    (tensorObjCofanIsColimit L.X S.X₁.X n) (tensorObjCofanIsColimit L.X S.X₂.X n)
    ((L ◁ S.f).f n) (whiskerFamily L S.f n) inferInstance (inj_comp_whiskerLeft L S.f n)

/-! ### Degreewise assembly of the tensored short exact sequence -/

/-- Applying `M ⊗ -` to a surjection of modules keeps it epi (no flatness needed). -/
theorem epi_whiskerLeft {X Y : ModuleCat.{u} R} (M : ModuleCat.{u} R) (g : X ⟶ Y) [Epi g] :
    Epi (M ◁ g) := by
  rw [ModuleCat.MonoidalCategory.whiskerLeft_def, ModuleCat.epi_iff_surjective]
  exact LinearMap.lTensor_surjective M ((ModuleCat.epi_iff_surjective g).mp ‹Epi g›)

/-- A map between coproduct cofans given summandwise by epis is epi
(companion to `cofanMap_mono`). -/
theorem cofanMap_epi {C : Type*} [Category C] {β : Type*} {A B : β → C}
    [Limits.HasCoproduct A] [Limits.HasCoproduct B]
    (c₁ : Limits.Cofan A) (c₂ : Limits.Cofan B) (hc₁ : Limits.IsColimit c₁)
    (hc₂ : Limits.IsColimit c₂) (φ : c₁.pt ⟶ c₂.pt) (ψ : ∀ b, A b ⟶ B b)
    (hsig : Epi (Limits.Sigma.map ψ))
    (hcomm : ∀ b, c₁.inj b ≫ φ = ψ b ≫ c₂.inj b) : Epi φ := by
  rw [cofanMap_eq_sigmaMap c₁ c₂ hc₁ hc₂ φ ψ hcomm]
  exact epi_comp _ _

/-- The map `L ⊗ S.g` is an epimorphism in every degree. -/
theorem tensor_g_epi (hse : S.ShortExact) (n : ℤ) :
    Epi ((L ◁ S.g).f n) := by
  have : ∀ b, Epi (whiskerFamily L S.g n b) := fun ⟨⟨p, q⟩, _⟩ ↦
    have : Epi (S.g.f q) := (hse.map_of_exact
      (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q)).epi_g
    epi_whiskerLeft (L.X p) (S.g.f q)
  exact cofanMap_epi (tensorObjCofan L.X S.X₂.X n) (tensorObjCofan L.X S.X₃.X n)
    (tensorObjCofanIsColimit L.X S.X₂.X n) (tensorObjCofanIsColimit L.X S.X₃.X n)
    ((L ◁ S.g).f n) (whiskerFamily L S.g n) (Limits.Sigma.map_epi _)
    (inj_comp_whiskerLeft L S.g n)

/-- A family of exact sequences of modules induces an exact sequence of their direct sums. -/
theorem _root_.DirectSum.lmap_exact {R : Type*} [Ring R] {ι : Type*} {A B C : ι → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, AddCommGroup (B i)] [∀ i, AddCommGroup (C i)]
    [∀ i, Module R (A i)] [∀ i, Module R (B i)] [∀ i, Module R (C i)]
    (f : ∀ i, A i →ₗ[R] B i) (g : ∀ i, B i →ₗ[R] C i)
    (h : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (DirectSum.lmap f) (DirectSum.lmap g) := by
  have hker : (fun i ↦ LinearMap.ker (g i)) = fun i ↦ LinearMap.range (f i) :=
    funext fun i ↦ LinearMap.exact_iff.mp (h i)
  rw [LinearMap.exact_iff, DirectSum.ker_lmap, DirectSum.range_lmap, hker]

/-- The direct sum of the maps composes to zero if the maps do. -/
private theorem lmap_comp_lmap_eq_zero {β : Type} {A B C : β → ModuleCat.{u} R}
    {ψf : ∀ b, A b ⟶ B b} {ψg : ∀ b, B b ⟶ C b}
    (hexact : ∀ b, Function.Exact (ψf b).hom (ψg b).hom) :
    (ModuleCat.ofHom (DirectSum.lmap (fun b ↦ (ψf b).hom)))
      ≫ (ModuleCat.ofHom (DirectSum.lmap (fun b ↦ (ψg b).hom))) = 0 := by
  have hcz : ∀ i, (ψg i).hom ∘ₗ (ψf i).hom = 0 := by
    intro i
    ext z
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    have hmem : (ψf i).hom z ∈ LinearMap.range (ψf i).hom := ⟨z, rfl⟩
    rw [← (LinearMap.exact_iff.mp (hexact i))] at hmem
    rw [LinearMap.mem_ker] at hmem
    simpa using hmem
  rw [← ModuleCat.ofHom_comp]
  rw [show (DirectSum.lmap (fun b ↦ (ψg b).hom)) ∘ₗ (DirectSum.lmap (fun b ↦ (ψf b).hom))
      = DirectSum.lmap (fun i ↦ (ψg i).hom ∘ₗ (ψf i).hom) from
    (DirectSum.lmap_comp (fun b ↦ (ψf b).hom) (fun b ↦ (ψg b).hom)).symm]
  rw [show (fun i ↦ (ψg i).hom ∘ₗ (ψf i).hom) = (fun _ ↦ (0 : _ →ₗ[R] _)) from funext hcz]
  ext x
  simp

/-- The point of a colimit cofan of modules is the direct sum. -/
private noncomputable def cofanIsoDirectSum {β : Type} [DecidableEq β] {A : β → ModuleCat.{u} R}
    {c : Limits.Cofan A} (hc : Limits.IsColimit c) :
    c.pt ≅ ModuleCat.of R (DirectSum β fun b ↦ A b) :=
  hc.coconePointUniqueUpToIso (Limits.coproductIsCoproduct A) ≪≫ ModuleCat.coprodIsoDirectSum A

/-- `cofanIsoDirectSum` carries the injections of the cofan to those of the direct sum. -/
private theorem inj_comp_cofanIsoDirectSum_hom {β : Type} [DecidableEq β] {A : β → ModuleCat.{u} R}
    {c : Limits.Cofan A} (hc : Limits.IsColimit c) (b : β) :
    c.inj b ≫ (cofanIsoDirectSum hc).hom =
      ModuleCat.ofHom (DirectSum.lof R β (fun i ↦ ↥(A i)) b) := by
  change c.inj b ≫ ((hc.coconePointUniqueUpToIso _).hom ≫ _) = _
  rw [← Category.assoc, show c.inj b ≫ _ = Limits.Sigma.ι A b from
    hc.comp_coconePointUniqueUpToIso_hom (Limits.coproductIsCoproduct A) ⟨b⟩,
    ModuleCat.ι_coprodIsoDirectSum_hom A b]

/-- `cofanIsoDirectSum` commutes with the maps given on the summands. -/
private theorem cofanIsoDirectSum_hom_comp_lmap {β : Type} [DecidableEq β]
    {A B : β → ModuleCat.{u} R}
    {c₁ : Limits.Cofan A} {c₂ : Limits.Cofan B} (hc₁ : Limits.IsColimit c₁)
    (hc₂ : Limits.IsColimit c₂) {φ : c₁.pt ⟶ c₂.pt} {ψ : ∀ b, A b ⟶ B b}
    (hcomm : ∀ b, c₁.inj b ≫ φ = ψ b ≫ c₂.inj b) :
    (cofanIsoDirectSum hc₁).hom ≫ ModuleCat.ofHom (DirectSum.lmap fun b ↦ (ψ b).hom) =
      φ ≫ (cofanIsoDirectSum hc₂).hom := by
  refine Limits.Cofan.IsColimit.hom_ext hc₁ _ _ fun b ↦ ?_
  rw [← Category.assoc, inj_comp_cofanIsoDirectSum_hom hc₁ b, ← Category.assoc, hcomm b,
    Category.assoc, inj_comp_cofanIsoDirectSum_hom hc₂ b, ← ModuleCat.ofHom_comp]
  ext z
  simp [DirectSum.lof_eq_of]

/-- A short complex of `ModuleCat R` whose three objects are colimit cofans, and whose two maps
act summandwise by `ψf, ψg` which are exact per summand, is exact. -/
theorem cofanMap_exact {β : Type} {A B C : β → ModuleCat.{u} R}
    (c₁ : Limits.Cofan A) (c₂ : Limits.Cofan B) (c₃ : Limits.Cofan C)
    (hc₁ : Limits.IsColimit c₁) (hc₂ : Limits.IsColimit c₂) (hc₃ : Limits.IsColimit c₃)
    (φf : c₁.pt ⟶ c₂.pt) (φg : c₂.pt ⟶ c₃.pt) (hfg : φf ≫ φg = 0)
    (ψf : ∀ b, A b ⟶ B b) (ψg : ∀ b, B b ⟶ C b)
    (hcommf : ∀ b, c₁.inj b ≫ φf = ψf b ≫ c₂.inj b)
    (hcommg : ∀ b, c₂.inj b ≫ φg = ψg b ≫ c₃.inj b)
    (hexact : ∀ b, Function.Exact (ψf b).hom (ψg b).hom) :
    (ShortComplex.mk φf φg hfg).Exact := by
  classical
  let D : ShortComplex (ModuleCat R) :=
    ShortComplex.mk (ModuleCat.ofHom (DirectSum.lmap (fun b ↦ (ψf b).hom)))
      (ModuleCat.ofHom (DirectSum.lmap (fun b ↦ (ψg b).hom))) (lmap_comp_lmap_eq_zero hexact)
  have hD : D.Exact := by
    rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    exact DirectSum.lmap_exact (fun b ↦ (ψf b).hom) (fun b ↦ (ψg b).hom) hexact
  let e : ShortComplex.mk φf φg hfg ≅ D :=
    ShortComplex.isoMk (cofanIsoDirectSum hc₁) (cofanIsoDirectSum hc₂) (cofanIsoDirectSum hc₃)
      (cofanIsoDirectSum_hom_comp_lmap hc₁ hc₂ hcommf)
      (cofanIsoDirectSum_hom_comp_lmap hc₂ hc₃ hcommg)
  exact ShortComplex.exact_of_iso e.symm hD

/-- The composite of the two summand whiskerings vanishes (degreewise `g ∘ f = 0`). -/
theorem summand_comp_zero (p q : ℤ) :
    ((L.X p) ◁ (S.f.f q)) ≫ ((L.X p) ◁ (S.g.f q)) = 0 := by
  have hsg : S.f.f q ≫ S.g.f q = 0 := by
    rw [← HomologicalComplex.comp_f, S.zero, HomologicalComplex.zero_f]
  rw [← MonoidalCategory.whiskerLeft_comp, hsg]
  apply ModuleCat.hom_ext
  rw [ModuleCat.hom_whiskerLeft, ModuleCat.hom_zero, LinearMap.lTensor_zero, ModuleCat.hom_zero]

/-- The whiskering `L ◁ -` maps zero to zero. -/
theorem whiskerLeft_zero_cochainComplex (X Y : CochainComplex (ModuleCat.{u} R) ℤ) :
    (L ◁ (0 : X ⟶ Y)) = 0 := by
  apply HomologicalComplex.hom_ext
  intro n
  apply Limits.Cofan.IsColimit.hom_ext (tensorObjCofanIsColimit L.X X.X n)
  rintro ⟨⟨p, q⟩, hpq⟩
  rw [HomologicalComplex.zero_f, Limits.comp_zero,
    inj_comp_whiskerLeft L (0 : X ⟶ Y) n ⟨(p, q), hpq⟩,
    show whiskerFamily L (0 : X ⟶ Y) n ⟨(p, q), hpq⟩ = 0 from by simp [whiskerFamily],
    Limits.zero_comp]

/-- The functor `L ⊗ -` preserves zero morphisms. -/
instance (priority := 10000) tensorLeftPreservesZeroMorphisms :
    (MonoidalCategory.tensorLeft L).PreservesZeroMorphisms where
  map_zero X Y := whiskerLeft_zero_cochainComplex L X Y

/-- Degreewise exactness in the middle of the evaluated tensored short complex: single-summand
exactness from right-exactness of tensoring (no flatness needed), assembled over the coproduct
`⊕_{p+q=n}`. See also [SGA, 7 VII 3.7.6]. -/
theorem tensor_exact_at (hse : S.ShortExact) (n : ℤ) :
    ((S.map (MonoidalCategory.tensorLeft L)).map
      (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) n)).Exact := by
  have hexact : ∀ b, Function.Exact (whiskerFamily L S.f n b).hom
      (whiskerFamily L S.g n b).hom := by
    rintro ⟨⟨p, q⟩, hpq⟩
    have hSESq :
        (S.map (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q)).ShortExact :=
      hse.map_of_exact _
    have hg : Function.Surjective (S.g.f q).hom :=
      (ModuleCat.epi_iff_surjective _).mp hSESq.epi_g
    have hExFun : Function.Exact (S.f.f q).hom (S.g.f q).hom :=
      (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact
        (S.map (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) q))).mp hSESq.exact
    have hlt : Function.Exact ((S.f.f q).hom.lTensor (L.X p))
        ((S.g.f q).hom.lTensor (L.X p)) := lTensor_exact (L.X p) hExFun hg
    rwa [ModuleCat.hom_whiskerLeft, ModuleCat.hom_whiskerLeft]
  have hfg : (L ◁ S.f).f n ≫ (L ◁ S.g).f n = 0 := by
    apply Limits.Cofan.IsColimit.hom_ext (tensorObjCofanIsColimit L.X S.X₁.X n)
    rintro ⟨⟨p, q⟩, hpq⟩
    rw [Limits.comp_zero, ← Category.assoc, inj_comp_whiskerLeft L S.f n, Category.assoc,
      inj_comp_whiskerLeft L S.g n, ← Category.assoc, summand_comp_zero L S p q,
      Limits.zero_comp]
  exact cofanMap_exact (tensorObjCofan L.X S.X₁.X n) (tensorObjCofan L.X S.X₂.X n)
    (tensorObjCofan L.X S.X₃.X n) (tensorObjCofanIsColimit L.X S.X₁.X n)
    (tensorObjCofanIsColimit L.X S.X₂.X n) (tensorObjCofanIsColimit L.X S.X₃.X n)
    ((L ◁ S.f).f n) ((L ◁ S.g).f n) hfg (whiskerFamily L S.f n) (whiskerFamily L S.g n)
    (inj_comp_whiskerLeft L S.f n) (inj_comp_whiskerLeft L S.g n) hexact

/-- The degree-`n` evaluated short complex of `S.map (tensorLeft L)` is short exact, packaged from
the mono/epi/exact pieces via `ShortComplex.ShortExact.mk`. See also [EGA, 0 6.7.4],
[EGA, IV 2.1.8], [SGA, 1 IV 1.1], [SGA, 4 XVII 4.1.1]. -/
theorem degreewise_shortExact (hse : S.ShortExact)
    (hflat : ∀ n : ℤ, Module.Flat R (S.X₃.X n)) (n : ℤ) :
    ((S.map (MonoidalCategory.tensorLeft L)).map
      (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) n)).ShortExact := by
  have : Mono ((S.map (MonoidalCategory.tensorLeft L)).map
      (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) n)).f := by
    change Mono ((L ◁ S.f).f n)
    exact tensor_f_mono L S hse hflat n
  have : Epi ((S.map (MonoidalCategory.tensorLeft L)).map
      (HomologicalComplex.eval (ModuleCat R) (ComplexShape.up ℤ) n)).g := by
    change Epi ((L ◁ S.g).f n)
    exact tensor_g_epi L S hse n
  exact ShortComplex.ShortExact.mk (tensor_exact_at L S hse n)

/-- If `0 → X₁ → X₂ → X₃ → 0` is a short exact sequence of complexes of `R`-modules with `X₃`
termwise flat, then tensoring on the left with any complex `L` gives a short exact sequence. See
also [EGA, 0 6.1.2], [EGA, IV 2.1.8], [SGA, 1 IV 1.1]. -/
theorem tensor_shortExact (hse : S.ShortExact) (hflat : ∀ n : ℤ, Module.Flat R (S.X₃.X n)) :
    (S.map (MonoidalCategory.tensorLeft L)).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _
    (degreewise_shortExact L S hse hflat)

/-- In a short exact sequence of complexes `0 → A → B → C → 0` with `A` and `B` acyclic, `C` is
acyclic. -/
theorem acyclic_X₃_of_acyclic_X₁_X₂ (T : ShortComplex (CochainComplex (ModuleCat.{u} R) ℤ))
    (hT : T.ShortExact) (h1 : T.X₁.Acyclic) (h2 : T.X₂.Acyclic) : T.X₃.Acyclic := by
  intro i
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hij : (ComplexShape.up ℤ).Rel i (i + 1) := by simp [ComplexShape.up_Rel]
  exact (hT.homology_exact₃ i (i + 1) hij).isZero_X₂
    ((h2 i).isZero_homology.eq_of_src _ _) ((h1 (i + 1)).isZero_homology.eq_of_tgt _ _)

/-! ### Main statements -/

/-- (1) If `K₁ = S.X₁` and `K₂ = S.X₂` are K-flat, then `K₃ = S.X₃` is K-flat. -/
theorem kFlat_X₃ (hse : S.ShortExact)
    (hflat : ∀ n : ℤ, Module.Flat R (S.X₃.X n)) (h1 : CochainComplex.KFlat S.X₁)
    (h2 : CochainComplex.KFlat S.X₂) : CochainComplex.KFlat S.X₃ := by
  intro L hL
  exact acyclic_X₃_of_acyclic_X₁_X₂ (S.map (MonoidalCategory.tensorLeft L))
    (tensor_shortExact L S hse hflat) (h1 L hL) (h2 L hL)

end KFlatTwoOutOfThree

variable (R : Type u) [CommRing R]

/-! ### Main statements -/

/-- (Stacks tag 0795, Lemma 15.60.4) If `K` and `L` are K-flat complexes of
`R`-modules, then `Tot(K ⊗_R L)` (i.e. the monoidal tensor product `K ⊗ L`) is
K-flat. -/
@[stacks 0795]
theorem CochainComplex.KFlat.tensor (K L : CochainComplex (ModuleCat R) ℤ)
    (hK : K.KFlat) (hL : L.KFlat) : (K ⊗ L).KFlat := by
  intro M hM
  exact HomologicalComplex.Acyclic.of_iso (α_ M K L) (hL (M ⊗ K) (hK M hM))
