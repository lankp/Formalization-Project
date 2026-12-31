/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/DerivedInternalHom.lean
StacksFrontier/Homology/HomComplex/Evaluation/TensorHom/ProjectiveComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction

/-!
# Composition of derived internal Homs

`R` is a commutative ring.  The derived tensor-Hom adjunction gives the derived tensor product,
`RHom`, the bijection `Hom(K, RHom(L, M)) ≃+ Hom(K ⊗ᴸ L, M)` and its form with `RHom` for `Hom`.

## Main definitions

All are in the namespace `DCAG.DerivedHom.DerivedInternalHom.Model`.

* `evaluation`: `RHom(L, M) ⊗ᴸ L ⟶ M`.
* `coevaluation`: `K ⟶ RHom(L, K ⊗ᴸ L)`.
* `composition`: `RHom(L, M) ⊗ᴸ RHom(K, L) ⟶ RHom(K, M)`.
* `diagonal`: `K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)`.

## Main results

* `composition_naturality_source`, `composition_dinaturality`, `composition_naturality_target`:
  composition is natural.
* `diagonal_naturality_tensor`, `diagonal_naturality_target`, `diagonal_naturality_source`: so is
  the diagonal.
* `composition_map`: composition with a map `B ⟶ RHom(K, L)` in terms of its transpose.

## References

* [Stacks: Section 0A5W](https://stacks.math.columbia.edu/tag/0A5W)
* [Stacks: Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks: Tag 0A65](https://stacks.math.columbia.edu/tag/0A65)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace DCAG.DerivedHom

namespace DerivedInternalHom.Model

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat R)]

/-- The derived tensor-Hom adjunction fixed by the canonical K-flat/K-injective construction. -/
abbrev adjunction (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat R)] : DerivedHomData R :=
  derivedHomAdjunction

/-- The derived tensor-product bifunctor on `D(R)`. -/
abbrev tensor (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat R)] := (adjunction R).tensor

/-- The derived internal-Hom bifunctor on `D(R)`, contravariant in the first argument. -/
abbrev hom (R : Type u) [CommRing R]
    [HasDerivedCategory (ModuleCat R)] := (adjunction R).hom

/-- The canonical derived tensor-Hom adjunction, additive and natural in all three variables. -/
abbrev homEquiv (K L M : DerivedCategory (ModuleCat R)) :
    (K ⟶ (hom R).obj (Opposite.op L, M)) ≃+
      ((tensor R).obj (K, L) ⟶ M) :=
  (adjunction R).homEquiv K L M

/-- The canonical functorial currying isomorphism for derived internal Hom. -/
abbrev curryingIso (K L M : DerivedCategory (ModuleCat R)) :
    (hom R).obj (Opposite.op K, (hom R).obj (Opposite.op L, M)) ≅
      (hom R).obj (Opposite.op ((tensor R).obj (K, L)), M) :=
  (derivedHomCurrying (R := R)).iso K L M

/-- Evaluation for derived internal Hom, obtained from the identity by the fixed adjunction. -/
noncomputable def evaluation (L M : DerivedCategory (ModuleCat R)) :
    (tensor R).obj ((hom R).obj (Opposite.op L, M), L) ⟶ M :=
  homEquiv ((hom R).obj (Opposite.op L, M)) L M
    (𝟙 ((hom R).obj (Opposite.op L, M)))

/-- The transpose of the identity on a derived tensor product. -/
noncomputable def coevaluation (K L : DerivedCategory (ModuleCat R)) :
    K ⟶ (hom R).obj (Opposite.op L, (tensor R).obj (K, L)) :=
  (homEquiv K L ((tensor R).obj (K, L))).symm
    (𝟙 ((tensor R).obj (K, L)))

/-- Composition of derived internal Homs `RHom(L, M) ⊗ᴸ RHom(K, L) ⟶ RHom(K, M)`, the transpose
under the fixed adjunction of evaluation composed with the inverse currying isomorphism. -/
noncomputable def composition (K L M : DerivedCategory (ModuleCat R)) :
    (tensor R).obj ((hom R).obj (Opposite.op L, M),
      (hom R).obj (Opposite.op K, L)) ⟶
        (hom R).obj (Opposite.op K, M) :=
  homEquiv ((hom R).obj (Opposite.op L, M))
      ((hom R).obj (Opposite.op K, L)) ((hom R).obj (Opposite.op K, M))
    ((hom R).map ((evaluation K L).op, 𝟙 M) ≫
      (curryingIso ((hom R).obj (Opposite.op K, L)) K M).inv)

/-- The tensor-Hom diagonal, obtained by tensoring coevaluation with the identity and then
composing internal Homs. -/
noncomputable def diagonal (K L M : DerivedCategory (ModuleCat R)) :
    (tensor R).obj (K, (hom R).obj (Opposite.op M, L)) ⟶
      (hom R).obj (Opposite.op M, (tensor R).obj (K, L)) :=
  (tensor R).map (coevaluation K L, 𝟙 ((hom R).obj (Opposite.op M, L))) ≫
    composition M L ((tensor R).obj (K, L))

/-- If a square commutes for the forward maps of two isomorphisms, it commutes for the inverses. -/
private theorem inv_comp_eq_of_hom_comp_eq {C : Type*} [Category C] {X Y X' Y' : C}
    (e : X ≅ Y) (e' : X' ≅ Y') {a : X ⟶ X'} {b : Y ⟶ Y'}
    (h : a ≫ e'.hom = e.hom ≫ b) : b ≫ e'.inv = e.inv ≫ a := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The inverse of the currying isomorphism `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)` is natural in
`K`. -/
theorem currying_inv_naturality_left
    {K K' L M : DerivedCategory (ModuleCat R)} (f : K' ⟶ K) :
    (hom R).map (((tensor R).map (f, 𝟙 L)).op, 𝟙 M) ≫
        (curryingIso K' L M).inv =
      (curryingIso K L M).inv ≫
        (hom R).map (f.op, 𝟙 ((hom R).obj (Opposite.op L, M))) := by
  exact inv_comp_eq_of_hom_comp_eq _ _ ((derivedHomCurrying (R := R)).naturality_left f)

/-- The inverse of the currying isomorphism `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)` is natural in
`L`. -/
theorem currying_inv_naturality_middle
    {K L L' M : DerivedCategory (ModuleCat R)} (f : L' ⟶ L) :
    (hom R).map (((tensor R).map (𝟙 K, f)).op, 𝟙 M) ≫
        (curryingIso K L' M).inv =
      (curryingIso K L M).inv ≫
        (hom R).map (𝟙 (Opposite.op K), (hom R).map (f.op, 𝟙 M)) := by
  exact inv_comp_eq_of_hom_comp_eq _ _ ((derivedHomCurrying (R := R)).naturality_middle f)

/-- The inverse of the currying isomorphism `RHom(K, RHom(L, M)) ≅ RHom(K ⊗ᴸ L, M)` is natural in
`M`. -/
theorem currying_inv_naturality_right
    {K L M M' : DerivedCategory (ModuleCat R)} (f : M ⟶ M') :
    (hom R).map (𝟙 (Opposite.op ((tensor R).obj (K, L))), f) ≫
        (curryingIso K L M').inv =
      (curryingIso K L M).inv ≫
        (hom R).map (𝟙 (Opposite.op K), (hom R).map (𝟙 (Opposite.op L), f)) := by
  exact inv_comp_eq_of_hom_comp_eq _ _ ((derivedHomCurrying (R := R)).naturality_right f)

/-- Composition `RHom(L, M) ⊗ᴸ RHom(K, L) ⟶ RHom(K, M)` of derived internal Homs is contravariantly
natural in its source `K`. -/
theorem composition_naturality_source
    {K K' L M : DerivedCategory (ModuleCat R)} (f : K' ⟶ K) :
    (tensor R).map
          (𝟙 ((hom R).obj (Opposite.op L, M)), (hom R).map (f.op, 𝟙 L)) ≫
        composition K' L M =
      composition K L M ≫ (hom R).map (f.op, 𝟙 M) := by
  unfold composition
  rw [← (adjunction R).homEquiv_dinaturality, ← (adjunction R).homEquiv_naturality_right]
  congr 1
  rw [Category.assoc, ← currying_inv_naturality_left, Category.assoc,
    ← currying_inv_naturality_middle]
  simp only [← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp,
    ← op_comp, Category.comp_id]
  congr 2
  exact congrArg (fun e ↦ (e.op, 𝟙 M))
    ((adjunction R).evaluation_naturality_left f)

/-- Composition `RHom(L, M) ⊗ᴸ RHom(K, L) ⟶ RHom(K, M)` of derived internal Homs is dinatural in
its middle object `L`. -/
theorem composition_dinaturality
    {K L L' M : DerivedCategory (ModuleCat R)} (f : L' ⟶ L) :
    (tensor R).map
          ((hom R).map (f.op, 𝟙 M), 𝟙 ((hom R).obj (Opposite.op K, L'))) ≫
        composition K L' M =
      (tensor R).map
          ((𝟙 ((hom R).obj (Opposite.op L, M)),
            ((hom R).map (𝟙 (Opposite.op K), f) :
              (hom R).obj (Opposite.op K, L') ⟶
                (hom R).obj (Opposite.op K, L))) :
            ((hom R).obj (Opposite.op L, M),
              (hom R).obj (Opposite.op K, L')) ⟶
            ((hom R).obj (Opposite.op L, M),
              (hom R).obj (Opposite.op K, L))) ≫
        composition K L M := by
  unfold composition
  rw [← (adjunction R).homEquiv_naturality_left, ← (adjunction R).homEquiv_dinaturality]
  congr 1
  rw [Category.assoc, ← currying_inv_naturality_left]
  simp only [← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp,
    ← op_comp, Category.comp_id]
  congr 2
  exact congrArg (fun e ↦ (e.op, 𝟙 M))
    ((adjunction R).evaluation_naturality_right f).symm

/-- Composition `RHom(L, M) ⊗ᴸ RHom(K, L) ⟶ RHom(K, M)` of derived internal Homs is covariantly
natural in its target `M`. -/
theorem composition_naturality_target
    {K L M M' : DerivedCategory (ModuleCat R)} (f : M ⟶ M') :
    (tensor R).map
          ((hom R).map (𝟙 (Opposite.op L), f),
            𝟙 ((hom R).obj (Opposite.op K, L))) ≫
        composition K L M' =
      composition K L M ≫ (hom R).map (𝟙 (Opposite.op K), f) := by
  unfold composition
  rw [← (adjunction R).homEquiv_naturality_left, ← (adjunction R).homEquiv_naturality_right]
  congr 1
  rw [Category.assoc, ← currying_inv_naturality_right]
  simp only [← Category.assoc, ← Functor.map_comp, CategoryTheory.prod_comp,
    Category.comp_id, Category.id_comp]

/-- Coevaluation `K ⟶ RHom(L, K ⊗ᴸ L)` is natural in `K`. -/
theorem coevaluation_naturality_left
    {K K' L : DerivedCategory (ModuleCat R)} (f : K ⟶ K') :
    f ≫ coevaluation K' L =
      coevaluation K L ≫ (hom R).map (𝟙 (Opposite.op L), (tensor R).map (f, 𝟙 L)) := by
  apply ((adjunction R).homEquiv K L _).injective
  rw [(adjunction R).homEquiv_naturality_left,
    (adjunction R).homEquiv_naturality_right]
  simp only [coevaluation, homEquiv, AddEquiv.apply_symm_apply,
    Category.comp_id, Category.id_comp]

/-- Coevaluation `K ⟶ RHom(L, K ⊗ᴸ L)` is dinatural in `L`. -/
theorem coevaluation_dinaturality
    {K L L' : DerivedCategory (ModuleCat R)} (f : L ⟶ L') :
    coevaluation K L ≫ (hom R).map (𝟙 (Opposite.op L), (tensor R).map (𝟙 K, f)) =
      coevaluation K L' ≫ (hom R).map (show (Opposite.op L', (tensor R).obj (K, L')) ⟶
        (Opposite.op L, (tensor R).obj (K, L')) from
        (f.op, 𝟙 ((tensor R).obj (K, L')))) := by
  apply ((adjunction R).homEquiv K L _).injective
  rw [(adjunction R).homEquiv_naturality_right, (adjunction R).homEquiv_dinaturality]
  simp only [coevaluation, homEquiv, AddEquiv.apply_symm_apply,
    Category.comp_id, Category.id_comp]

/-- The tensor-Hom diagonal `K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` is covariantly natural in the
tensor factor `K`. -/
theorem diagonal_naturality_tensor
    {K K' L M : DerivedCategory (ModuleCat R)} (f : K ⟶ K') :
    (tensor R).map (f, 𝟙 ((hom R).obj (Opposite.op M, L))) ≫
        diagonal K' L M =
      diagonal K L M ≫
        (hom R).map (𝟙 (Opposite.op M), (tensor R).map (f, 𝟙 L)) := by
  unfold diagonal
  rw [Category.assoc, ← composition_naturality_target]
  simp only [← Category.assoc, (adjunction R).tensor_map_comp, Category.comp_id]
  rw [coevaluation_naturality_left f]

/-- The tensor-Hom diagonal `K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` is covariantly natural in the
internal-Hom target `L`. -/
theorem diagonal_naturality_target
    {K L L' M : DerivedCategory (ModuleCat R)} (f : L ⟶ L') :
    (tensor R).map (𝟙 K, (hom R).map (𝟙 (Opposite.op M), f)) ≫
        diagonal K L' M =
      diagonal K L M ≫
        (hom R).map (𝟙 (Opposite.op M), (tensor R).map (𝟙 K, f)) := by
  unfold diagonal
  rw [Category.assoc, ← composition_naturality_target]
  simp only [← Category.assoc, (adjunction R).tensor_map_comp,
    Category.comp_id, Category.id_comp]
  rw [coevaluation_dinaturality f]
  simpa only [← Category.assoc, (adjunction R).tensor_map_comp,
    Category.comp_id, Category.id_comp] using
    congrArg ((tensor R).map (show
      (K, (hom R).obj (Opposite.op M, L)) ⟶
        ((hom R).obj (Opposite.op L', (tensor R).obj (K, L')),
          (hom R).obj (Opposite.op M, L)) from
      (coevaluation K L', 𝟙 ((hom R).obj (Opposite.op M, L)))) ≫ ·)
      (composition_dinaturality (K := M) (M := (tensor R).obj (K, L')) f).symm

/-- The tensor-Hom diagonal `K ⊗ᴸ RHom(M, L) ⟶ RHom(M, K ⊗ᴸ L)` is contravariantly natural in the
internal-Hom source `M`. -/
theorem diagonal_naturality_source
    {K L M M' : DerivedCategory (ModuleCat R)} (f : M' ⟶ M) :
    (tensor R).map (𝟙 K, (hom R).map (f.op, 𝟙 L)) ≫
        diagonal K L M' =
      diagonal K L M ≫
        (hom R).map (f.op, 𝟙 ((tensor R).obj (K, L))) := by
  unfold diagonal
  rw [Category.assoc, ← composition_naturality_source]
  simp only [← Category.assoc, (adjunction R).tensor_map_comp,
    Category.comp_id, Category.id_comp]

/-- Composition of derived internal Homs, precomposed with the tensor product of `a` and `b`, is
the transpose of the composite of `a`, precomposition with the transpose of `b`, and the inverse of
the currying isomorphism. -/
theorem composition_map
    {K L M A B : DerivedCategory (ModuleCat R)}
    (a : A ⟶ (hom R).obj (Opposite.op L, M))
    (b : B ⟶ (hom R).obj (Opposite.op K, L)) :
    (tensor R).map (a, b) ≫ composition K L M =
      homEquiv A B ((hom R).obj (Opposite.op K, M))
        (a ≫ (hom R).map ((homEquiv B K L b).op, 𝟙 M) ≫ (curryingIso B K M).inv) := by
  have hb : homEquiv B K L b = (tensor R).map (b, 𝟙 K) ≫ evaluation K L := by
    simpa only [evaluation, Category.comp_id] using
      (adjunction R).homEquiv_naturality_left b (𝟙 _)
  have hm := (hom R).map_comp (show (Opposite.op L, M) ⟶
      (Opposite.op ((tensor R).obj ((hom R).obj (Opposite.op K, L), K)), M) from
        ((evaluation K L).op, 𝟙 M))
    (show _ ⟶ (Opposite.op ((tensor R).obj (B, K)), M) from
      (((tensor R).map (b, 𝟙 K)).op, 𝟙 M))
  rw [prod_comp, ← op_comp, Category.comp_id, ← hb] at hm
  rw [hm, Category.assoc, currying_inv_naturality_left, ← Category.assoc, ← Category.assoc,
    (adjunction R).homEquiv_dinaturality, (adjunction R).homEquiv_naturality_left, composition,
    (adjunction R).homEquiv_naturality_left]
  simp only [← Category.assoc, (adjunction R).tensor_map_comp, Category.id_comp,
    Category.comp_id]

end DerivedInternalHom.Model

end DCAG.DerivedHom
