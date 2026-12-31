/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FppfMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.SheafOfTypes

/-!
# Descent of morphisms to a sheaf

Let `f i : X i ⟶ F` be morphisms of presheaves of types on a site such that every section of `F`
lifts locally to one of the `X i`.

## Main results

* `CategoryTheory.Presieve.IsSheaf.existsUnique_desc`: morphisms `g i : X i ⟶ Z` to a sheaf that
  agree on the fibre products `X i ×[F] X j` are the restrictions of a unique morphism `F ⟶ Z`.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe w

namespace CategoryTheory.Presieve.IsSheaf

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {I : Type*}
  {X : I → Cᵒᵖ ⥤ Type w} {F Z : Cᵒᵖ ⥤ Type w} {f : ∀ i, X i ⟶ F} {g : ∀ i, X i ⟶ Z}

/-- For a section `y` of `F` there is a unique section `z` of `Z` that restricts to `g i x` wherever
`y` restricts to `f i x`. -/
private theorem existsUnique_section (hZ : Presieve.IsSheaf J Z)
    (hf : ∀ (T : C) (y : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃W : C⦄ (k : W ⟶ T), R k →
      ∃ (i : I) (x : (X i).obj (op W)), (f i).app (op W) x = F.map k.op y)
    (hg : ∀ (i j : I) (W : C) (x : (X i).obj (op W)) (x' : (X j).obj (op W)),
      (f i).app (op W) x = (f j).app (op W) x' → (g i).app (op W) x = (g j).app (op W) x')
    (T : C) (y : F.obj (op T)) :
    ∃! z : Z.obj (op T), ∀ (W : C) (k : W ⟶ T) (i : I) (x : (X i).obj (op W)),
      (f i).app (op W) x = F.map k.op y → Z.map k.op z = (g i).app (op W) x := by
  obtain ⟨R, hR, h⟩ := hf T y
  choose i x hx using h
  have hx' {W V : C} (r : V ⟶ W) (k : W ⟶ T) (hk : R k) :
      (f (i k hk)).app (op V) ((X (i k hk)).map r.op (x k hk)) = F.map (r ≫ k).op y := by
    rw [NatTrans.naturality_apply, hx, op_comp, Functor.map_comp_apply]
  let s : Presieve.FamilyOfElements Z R.arrows := fun W k hk ↦ (g (i k hk)).app (op W) (x k hk)
  have hs : s.Compatible := by
    intro W₁ W₂ P e₁ e₂ k₁ k₂ h₁ h₂ he
    change Z.map e₁.op ((g _).app _ _) = Z.map e₂.op ((g _).app _ _)
    rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
    refine hg _ _ _ _ _ ?_
    rw [hx', hx', he]
  obtain ⟨z, hz, hzu⟩ := hZ R hR s hs
  refine ⟨z, fun W k i' x' hx'' ↦ ?_, fun z' hz' ↦ hzu z' fun W k hk ↦ hz' W k _ _ (hx k hk)⟩
  refine (hZ (R.pullback k) (J.pullback_stable k hR)).isSeparatedFor.ext fun V r hr ↦ ?_
  rw [← Functor.map_comp_apply, ← op_comp, hz (r ≫ k) hr, ← NatTrans.naturality_apply]
  refine hg _ _ _ _ _ ?_
  refine (hx (r ≫ k) hr).trans ?_
  rw [NatTrans.naturality_apply, hx'', ← Functor.map_comp_apply, ← op_comp]

/-- Let `f i : X i ⟶ F` be morphisms of presheaves such that every section of `F` lifts locally to
one of the `X i`, and let `Z` be a sheaf. Morphisms `g i : X i ⟶ Z` that agree on the fibre products
`X i ×[F] X j` are the restrictions of a unique morphism `F ⟶ Z`. -/
theorem existsUnique_desc (hZ : Presieve.IsSheaf J Z)
    (hf : ∀ (T : C) (y : F.obj (op T)), ∃ R ∈ J T, ∀ ⦃W : C⦄ (k : W ⟶ T), R k →
      ∃ (i : I) (x : (X i).obj (op W)), (f i).app (op W) x = F.map k.op y)
    {P : I → I → Cᵒᵖ ⥤ Type w} {p : ∀ i j, P i j ⟶ X i} {q : ∀ i j, P i j ⟶ X j}
    (sq : ∀ i j, IsPullback (p i j) (q i j) (f i) (f j)) (hg : ∀ i j, p i j ≫ g i = q i j ≫ g j) :
    ∃! d : F ⟶ Z, ∀ i, f i ≫ d = g i := by
  have hg' (i j : I) (W : C) (x : (X i).obj (op W)) (x' : (X j).obj (op W))
      (h : (f i).app (op W) x = (f j).app (op W) x') :
      (g i).app (op W) x = (g j).app (op W) x' := by
    obtain ⟨z, rfl, rfl⟩ :=
      Types.exists_of_isPullback ((sq i j).map ((evaluation _ _).obj (op W))) x x' h
    exact congrArg (fun k ↦ k.app (op W) z) (hg i j)
  choose s hs hsu using hZ.existsUnique_section hf hg'
  let d : F ⟶ Z :=
    { app T := TypeCat.ofHom (s T.unop)
      naturality T' T k := by
        ext y
        refine (hsu T.unop (F.map k y) (Z.map k (s T'.unop y)) fun W r i x hx ↦ ?_).symm
        have h := hs T'.unop y W (r ≫ k.unop) i x (by simp [hx])
        simpa using h }
  refine ⟨d, fun i ↦ ?_, fun d' hd' ↦ ?_⟩
  · ext T x
    change s T.unop ((f i).app T x) = (g i).app T x
    simpa using hs T.unop ((f i).app T x) T.unop (𝟙 _) i x (by simp)
  · ext T y
    refine hsu T.unop y _ fun W k i x hx ↦ ?_
    change Z.map k.op (d'.app T y) = (g i).app (op W) x
    rw [← NatTrans.naturality_apply, ← hx]
    exact congrArg (fun m ↦ m.app (op W) x) (hd' i)

end CategoryTheory.Presieve.IsSheaf

end
