/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuasiSeparatedAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae

/-!
# Quasi-compact open subspaces and quasi-compact inclusions

An open subspace of a quasi-compact and quasi-separated algebraic space is quasi-compact if and only
if its inclusion is.

## Main results

* `AlgebraicGeometry.Space.compactSpace_of_isAbsolutelyQuasiSeparated`: the fibre product of two
  quasi-compact schemes over a quasi-separated algebraic space is quasi-compact.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isQuasiCompactSpace`: **Stacks 073B, (1)**, a morphism
  from a quasi-compact to a quasi-separated algebraic space is quasi-compact.
* `AlgebraicGeometry.Space.isQuasiCompact_iff_isQuasiCompactSpace_openSubspace`: the inclusion of an
  open subspace is quasi-compact if and only if the subspace is, in a quasi-compact quasi-separated
  space ([Stacks, Tag 0855], (1) ⟺ (2)).

## References

* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
* [Stacks Project, Tag 0855](https://stacks.math.columbia.edu/tag/0855)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MorphismProperty

universe v u

namespace DCAG.Spaces

/-- If `P` is the fibre product of `a` and `a'` over `F`, then it is the fibre product of the
diagonal of `F` with `prod.map a a'`. -/
theorem isPullback_diag_prodMap {C : Type u} [Category.{v} C] {F A A' : C} {a : A ⟶ F} {a' : A' ⟶ F}
    [HasBinaryProduct F F] [HasBinaryProduct A A'] {P : C} {p₁ : P ⟶ A} {p₂ : P ⟶ A'}
    (h : IsPullback p₁ p₂ a a') :
    IsPullback (p₁ ≫ a) (prod.lift p₁ p₂) (diag F) (prod.map a a') := by
  have comm : (p₁ ≫ a) ≫ diag F = prod.lift p₁ p₂ ≫ prod.map a a' := by
    refine prod.hom_ext ?_ ?_ <;> simp [h.w]
  have h1 : ∀ s : PullbackCone (diag F) (prod.map a a'), s.fst = (s.snd ≫ prod.fst) ≫ a := by
    intro s
    simpa using s.condition =≫ prod.fst
  have h2 : ∀ s : PullbackCone (diag F) (prod.map a a'), s.fst = (s.snd ≫ prod.snd) ≫ a' := by
    intro s
    simpa using s.condition =≫ prod.snd
  refine ⟨⟨comm⟩, ⟨PullbackCone.IsLimit.mk comm
    (fun s ↦ h.lift (s.snd ≫ prod.fst) (s.snd ≫ prod.snd) ((h1 s).symm.trans (h2 s))) ?_ ?_ ?_⟩⟩
  · intro s
    rw [← Category.assoc, h.lift_fst, h1]
  · intro s
    refine prod.hom_ext ?_ ?_ <;> simp [h.lift_fst, h.lift_snd]
  · intro s m hm₁ hm₂
    refine h.hom_ext ?_ ?_
    · rw [h.lift_fst, ← hm₂]; simp
    · rw [h.lift_snd, ← hm₂]; simp

/-- Quasi-compactness of schemes is invariant under isomorphisms. -/
theorem compactSpace_of_iso {X Y : Scheme.{u}} (e : X ≅ Y) (h : CompactSpace X) :
    CompactSpace Y :=
  @Homeomorph.compactSpace _ _ _ _ h (TopCat.homeoOfIso (asIso e.hom.base))

end DCAG.Spaces

namespace AlgebraicGeometry.Space

open DCAG.Spaces

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The structure morphism of a quasi-compact object of the site over the terminal scheme is
quasi-compact. -/
private theorem quasiCompact_hom_of_compactSpace
    (A : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)
    (hA : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A)) :
    QuasiCompact (B.inclusion.map A.hom) := by
  have h : B.inclusion.map A.hom =
      (terminal.from ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A) :
        _ ⟶ ⊤_ Scheme.{u}) := terminal.hom_ext _ _
  rw [h]
  exact (compactSpace_iff_quasiCompact _).mp hA

/-- A fibre product of two quasi-compact schemes over the terminal scheme is quasi-compact. -/
theorem compactSpace_of_isPullback_hom {A A' P : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal}
    {p₁ : P ⟶ A} {p₂ : P ⟶ A'} (hpb : IsPullback p₁.left p₂.left A.hom A'.hom)
    (hA : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A))
    (hA' : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A')) :
    CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj P) := by
  have hq : QuasiCompact (B.inclusion.map A.hom) := quasiCompact_hom_of_compactSpace B A hA
  refine compactSpace_of_iso (hpb.map B.inclusion).isoPullback.symm ?_
  exact @QuasiCompact.compactSpace_of_compactSpace _ _
    (Limits.pullback.snd (B.inclusion.map A.hom) (B.inclusion.map A'.hom)) _ hA'

/-- Let `X` be a presheaf over the terminal scheme with quasi-compact diagonal. The fibre product
over `X` of two quasi-compact schemes is quasi-compact. -/
private theorem compactSpace_of_isQuasiSeparatedOver
    {X : (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u}
    (hX : IsQuasiSeparatedOver B (⊤_ Scheme.{u}) B.contains_terminal X)
    {A W Q : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal} {c : yoneda.obj A ⟶ X}
    {g : yoneda.obj W ⟶ X}
    {q₁ : Q ⟶ A} {q₂ : Q ⟶ W} (sq : IsPullback (yoneda.map q₁) (yoneda.map q₂) c g)
    (hA : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj A))
    (hW : CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj W)) :
    CompactSpace ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).obj Q) := by
  have : HasBinaryProducts (BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  let i := prodComparison (yoneda : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal ⥤ _) A W
  have : IsIso i := inferInstanceAs (IsIso (prodComparison _ A W))
  have hlift : yoneda.map (prod.lift q₁ q₂) ≫ i = prod.lift (yoneda.map q₁) (yoneda.map q₂) := by
    refine prod.hom_ext ?_ ?_ <;> simp [i, ← yoneda.map_comp]
  have hqc := hX.property _ _ _ (CategoryTheory.IsPullback.of_snd_comp_isIso (i := i)
    (by rw [hlift]; exact isPullback_diag_prodMap sq))
  exact @QuasiCompact.compactSpace_of_compactSpace _ _
    ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) B.contains_terminal).map (prod.lift q₁ q₂)) hqc
    (compactSpace_of_isPullback_hom B
      (CategoryTheory.Over.isPullback_of_binaryFan_isLimit (BinaryFan.mk prod.fst prod.snd)
        (prodIsProd _ _)) hA hW)

/-- The fibre product of two quasi-compact schemes over a quasi-separated algebraic space is
quasi-compact. -/
theorem compactSpace_of_isAbsolutelyQuasiSeparated
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X)
    {A W Q : BigFppfOver B S hS} {c : yoneda.obj A ⟶ X} {g : yoneda.obj W ⟶ X}
    {q₁ : Q ⟶ A} {q₂ : Q ⟶ W}
    (hsq : IsPullback (yoneda.map q₁) (yoneda.map q₂) c g)
    (hA : CompactSpace ((BigFppfOver.toScheme B S hS).obj A))
    (hW : CompactSpace ((BigFppfOver.toScheme B S hS).obj W)) :
    CompactSpace ((BigFppfOver.toScheme B S hS).obj Q) := by
  let f : B.obj hS ⟶ B.obj B.contains_terminal := ⟨terminal.from S⟩
  let L := OverShriek.relocalizePresheafFunctor f
  have e := OverShriek.relocalizeYonedaIso f
  have sq : IsPullback (yoneda.map ((Over.map f).map q₁)) (yoneda.map ((Over.map f).map q₂))
      ((e.app A).inv ≫ L.map c) ((e.app W).inv ≫ L.map g) := by
    refine (hsq.map L).of_iso (e.app Q) (e.app A) (e.app W) (Iso.refl _) ?_ ?_ ?_ ?_
    · exact e.hom.naturality q₁
    · exact e.hom.naturality q₂
    · simp
    · simp
  exact compactSpace_of_isQuasiSeparatedOver B hXqs sq hA hW

/-- **Stacks 073B, (1).** A morphism from a quasi-compact algebraic space to a quasi-separated
algebraic space is quasi-compact. -/
@[stacks 073B "part (1)", sga "4 VI 1.14" "(i), algebraic spaces"]
theorem isQuasiCompact_of_isQuasiCompactSpace
    {X U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X)
    (hUqc : IsQuasiCompactSpace B S hS U) (ι : U ⟶ X) :
    IsQuasiCompact B S hS ι := by
  refine isQuasiCompact_of_forall_yoneda B S hS fun W g hW ↦ ?_
  obtain ⟨P, b, hP, hs, he⟩ := hUqc
  have sq : IsPullback (pullback.snd g (b ≫ ι)) _ b (pullback.snd g ι) :=
    IsPullback.of_bot' (IsPullback.of_hasPullback g (b ≫ ι)).flip
      (IsPullback.of_hasPullback g ι).flip
  refine IsQuasiCompactSpace.of_surjective_etale B S hS
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq hs)
    ((MorphismProperty.relative_isStableUnderBaseChange _).of_isPullback sq
      (presheaf_etale_of_isEtale B S hS he)) ?_
  have : HasBinaryProducts (BigFppfOver B S hS) :=
    CategoryTheory.Over.ConstructProducts.over_binaryProduct_of_pullback
  have hpb := (hX.diagonal_representable.of_diag (b ≫ ι)).isPullback' g
  exact (isQuasiCompactSpace_yoneda_obj B S hS
    (compactSpace_of_isAbsolutelyQuasiSeparated B S hS hXqs hpb hP hW)).of_iso B S hS
      hpb.flip.isoPullback

/-- **Stacks 0855, (1) ⟺ (2).** The inclusion of an open subspace `U` of a quasi-compact and
quasi-separated algebraic space is quasi-compact if and only if `U` is. -/
@[stacks 0855 "parts (1) and (2)"]
theorem isQuasiCompact_iff_isQuasiCompactSpace_openSubspace
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (U : {U : Subfunctor X.1 // IsOpenSubspace B S hS U}) :
    IsQuasiCompact B S hS U.1.ι ↔ IsQuasiCompactSpace B S hS U.1.toFunctor := by
  refine ⟨fun h ↦ ?_, fun h ↦ isQuasiCompact_of_isQuasiCompactSpace B S hS X.2 hXqs h _⟩
  exact (h X.1 X.2 hXqc (𝟙 X.1)).of_iso B S hS
    (IsPullback.of_vert_isIso (f := 𝟙 X.1) (fst := U.1.ι) (snd := 𝟙 U.1.toFunctor)
      ⟨by simp⟩).isoPullback.symm

end AlgebraicGeometry.Space

end
