/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor

public import Preliminaries.ModulesOnSites.Sheaf.BilinearSourceNaturality
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsLocalIso
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Tensor
public import Preliminaries.Tags.StacksAttribute

/-! # Pullback of a tensor product of sheaves of modules along a morphism of ringed topoi

Let `(f, f♯) : (Sh(C), O_C) ⟶ (Sh(D), O_D)` be a morphism of ringed topoi. **Stacks 03EL** is the
canonical isomorphism

`f^*(F ⊗_{O_D} G) ≅ f^*F ⊗_{O_C} f^*G`,

natural in the two sheaves of `O_D`-modules `F` and `G`.

The proof is the chain of bijections recorded in
`Preliminaries.ModulesOnSites.Sheaf.InverseImageTensor`. For a sheaf of
`O_C`-modules `N`:

1. `Hom_{O_C}(f^*(F ⊗ G), N) = Hom_{O_D}(F ⊗ G, f_*N)` — Stacks 03D7;
2. `Hom_{O_D}(F ⊗ G, f_*N) = Bilin_{O_D}(F × G, f_*N)` — the universal property of the tensor
   product sheaf;
3. `Bilin_{O_D}(F × G, f_*N) = Bilin_{f⁻¹O_D}(f⁻¹F × f⁻¹G, N|_{f⁻¹O_D})` — the step the source
   calls the interesting one, Stacks 03D3;
4. `Bilin_{f⁻¹O_D}(f⁻¹F × f⁻¹G, N|) = Hom_{f⁻¹O_D}(f⁻¹F ⊗_{f⁻¹O_D} f⁻¹G, N|)` — the universal
   property again, over the inverse-image structure sheaf;
5. `Hom_{f⁻¹O_D}(f⁻¹F ⊗ f⁻¹G, N|) = Hom_{O_C}(O_C ⊗_{f⁻¹O_D} (f⁻¹F ⊗ f⁻¹G), N)` — Stacks 03CZ;
6. `Hom_{O_C}(O_C ⊗_{f⁻¹O_D} (f⁻¹F ⊗ f⁻¹G), N) = Hom_{O_C}(f^*F ⊗_{O_C} f^*G, N)` — base change
   of a tensor product, Stacks 03CU.

Each link is natural in `N` and in the pair `(F, G)`, so
`CategoryTheory.Functor.natIsoOfHomEquiv` turns the composite into an isomorphism of bifunctors.
Step 5 is where the pullback of Stacks 03D6 part (2) factors as the inverse image followed by
extension of scalars, and step 6 is where that extension of scalars is seen to be monoidal.

## Main definitions

* `DCAG.SheafOfModules.pullbackTensorHomEquiv`: the composite bijection, assembled from the six
  steps `pullbackTensorStep1` … `pullbackTensorStep6`.
* `DCAG.SheafOfModules.pullbackTensorIso`: **Tag 03EL**, the natural isomorphism of bifunctors.

## Main results

* `DCAG.Sheaves.RingedToposModules.extendScalarsTensorIso_hom_naturality`: base change of a
  tensor product of sheaves of modules is natural in the two modules.
* `DCAG.SheafOfModules.pullbackTensorHomEquiv_naturality` and
  `DCAG.SheafOfModules.pullbackTensorHomEquiv_precomp`: the composite bijection is natural in
  the sheaf of values and in the two source modules.

## Implementation notes

The six steps are separate definitions, each with its type written out, rather than one long
`Equiv.trans`. The reason is not readability: the objects at the seams have two spellings each —
`(DCAG.SheafOfModules.Tensor.sheafTensor Y.J).obj (F, G)` against
`DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O.obj _ F G`,
`DCAG.SheafOfModules.Tensor.ringSheaf Y.O` against
`DCAG.Sheaves.RingedToposModules.commRingSheaf Y.J Y.O.obj _`,
`(pushforwardModules f).obj N` against `(directImageModules _ _).obj ((restrictScalars _).obj N)` —
and the two members of each pair are definitionally equal only at *default* transparency, because
`CategoryTheory.sheafCompose` and `DCAG.SheafOfModules.TensorSheafification.structureSheaf` are
plain definitions. Written as a single `Equiv.trans` the composite elaborates (elaboration checks
definitional equality at default transparency) but is then opaque to `rw` and to `simp`, which
unify at `reducible`: even
`Equiv.trans_apply` fails to fire on it, and Lean reports that the goal is not type-correct at the
`implicit` level. Declaring each step at one chosen spelling of its source and target, so that
consecutive steps agree *syntactically*, absorbs every one of those definitional equalities into
the declared types once and makes the naturality proofs ordinary rewrites. This is the
"make the two share one spelling by construction" move, applied to the seams of a composite rather
than to a single call site.

Likewise `DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso_hom_eq` and
`DCAG.SheafOfModules.TensorSheafification.sheafificationUnit_naturality` restate two facts of
Tag 05NA with the sheaf of rings spelled `DCAG.Sheaves.RingedToposModules.commRingSheaf J A h`
rather than `DCAG.SheafOfModules.TensorSheafification.structureSheaf A h`; both hold by
definition. The point is that `commRingSheaf` is an `abbrev`, so instance search can see through
`(commRingSheaf J A h).obj` to `A ⋙ forget₂ _ _` and find the monoidal structure on presheaves of
modules, whereas it cannot see through
`(DCAG.SheafOfModules.TensorSheafification.structureSheaf A h).obj`, and the monoidal product
`⊗ₘ` of Tag 05NA's own statements therefore fails to elaborate when it is reached from outside
that file.

## References

* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03D6](https://stacks.math.columbia.edu/tag/03D6)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
* [Stacks Project, Tag 0GMW](https://stacks.math.columbia.edu/tag/0GMW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CategoryTheory.Sheaf
open AlgebraicGeometry.SheafOfModules DCAG.Sheaves.RingedToposModules
  DCAG.PresheafOfModules.ChangeOfRings
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

/-! ## Three pieces of category-theoretic bookkeeping -/

namespace DCAG.SheafOfModules

section Squares

universe v₁ u₁

variable {D : Type u₁} [Category.{v₁} D]

/-- Two commuting squares side by side commute. -/
lemma square_horiz_paste {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : D} {m : X₁ ⟶ X₂} {p : Y₁ ⟶ Y₂} {n : Z₁ ⟶ Z₂}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {g₁ : Y₁ ⟶ Z₁} {g₂ : Y₂ ⟶ Z₂}
    (h₁ : m ≫ f₂ = f₁ ≫ p) (h₂ : p ≫ g₂ = g₁ ≫ n) :
    m ≫ f₂ ≫ g₂ = (f₁ ≫ g₁) ≫ n := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, Category.assoc]

/-- A square whose two horizontal edges are the inverse of an isomorphism followed by a morphism
commutes as soon as the square of the isomorphisms and the square of the morphisms do. -/
lemma square_of_inv_comp {X X' Y Y' Z Z' : D} (e : X ≅ Y) (e' : X' ≅ Y')
    (g : X ⟶ Z) (g' : X' ⟶ Z') {m : Y ⟶ Y'} {m' : X ⟶ X'} {n : Z ⟶ Z'}
    (h₁ : m' ≫ e'.hom = e.hom ≫ m) (h₂ : m' ≫ g' = g ≫ n) :
    m ≫ e'.inv ≫ g' = (e.inv ≫ g) ≫ n := by
  rw [← cancel_epi e.hom, ← Category.assoc, ← h₁, Category.assoc, Iso.hom_inv_id_assoc, h₂,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- A naturality square for the forward maps of two isomorphisms gives one for their inverses. -/
lemma inv_square_of_hom_square {X X' Y Y' : D} (e : X ≅ Y) (e' : X' ≅ Y')
    {m : X ⟶ X'} {n : Y ⟶ Y'} (h : m ≫ e'.hom = e.hom ≫ n) :
    e.inv ≫ m = n ≫ e'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- A commuting square whose horizontal edges are three-fold composites, flanked by two more
commuting squares, gives a commuting square whose horizontal edges are the five-fold composites. -/
lemma square_conj {X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ S₁ S₂ T₁ T₂ : D} {a : X₁ ⟶ X₂} {b : Y₁ ⟶ Y₂}
    {c : Z₁ ⟶ Z₂} {d : W₁ ⟶ W₂} {p₁ : X₁ ⟶ Y₁} {p₂ : X₂ ⟶ Y₂} {s₁ : Y₁ ⟶ S₁} {s₂ : Y₂ ⟶ S₂}
    {t₁ : S₁ ⟶ T₁} {t₂ : S₂ ⟶ T₂} {u₁ : T₁ ⟶ Z₁} {u₂ : T₂ ⟶ Z₂} {q₁ : Z₁ ⟶ W₁} {q₂ : Z₂ ⟶ W₂}
    (h₁ : a ≫ p₂ = p₁ ≫ b) (h₂ : b ≫ s₂ ≫ t₂ ≫ u₂ = (s₁ ≫ t₁ ≫ u₁) ≫ c)
    (h₃ : c ≫ q₂ = q₁ ≫ d) :
    a ≫ p₂ ≫ s₂ ≫ t₂ ≫ u₂ ≫ q₂ = (p₁ ≫ s₁ ≫ t₁ ≫ u₁ ≫ q₁) ≫ d := by
  simp only [Category.assoc] at h₂ ⊢
  rw [reassoc_of% h₁, reassoc_of% h₂, h₃]

/-- A functor carries a commuting square to a commuting square. -/
private lemma map_comp_congr_comp {E : Type*} [Category E] (Φ : D ⥤ E) {X₁ X₂ Y₁ Y₂ : D}
    {a : X₁ ⟶ X₂} {b : X₂ ⟶ Y₂} {c : X₁ ⟶ Y₁} {d : Y₁ ⟶ Y₂} (h : a ≫ b = c ≫ d) :
    Φ.map a ≫ Φ.map b = Φ.map c ≫ Φ.map d := by
  rw [← Φ.map_comp, h, Φ.map_comp]

end Squares

end DCAG.SheafOfModules

/-! ## Tag 05NA at the spelling instance search can see through -/

namespace DCAG.SheafOfModules.TensorSheafification

universe w v u

section Spelling

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  (𝒪 : Cᵒᵖ ⥤ CommRingCat.{w}) (h𝒪 : Presheaf.IsSheaf J (ringPresheaf 𝒪))

/-- The comparison isomorphism of Tag 05NA is the sheafification of the tensor of the two
sheafification units. This is `DCAG.SheafOfModules.TensorSheafification.tensorSheafifyComparison`
  with the sheaf of rings
spelled as the underlying sheaf of rings of a presheaf of commutative rings. -/
lemma tensorSheafifyIso_hom_eq (P Q : PresheafOfModules.{w} (ringPresheaf 𝒪)) :
    (tensorSheafifyIso 𝒪 h𝒪 P Q).hom =
      (PresheafOfModules.sheafification (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).map
        ((PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).unit.app P ⊗ₘ
          (PresheafOfModules.sheafificationAdjunction
            (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).unit.app Q) := rfl

/-- The unit of the sheafification of presheaves of modules is natural. -/
lemma sheafificationUnit_naturality {P P' : PresheafOfModules.{w} (ringPresheaf 𝒪)} (a : P ⟶ P') :
    a ≫ (PresheafOfModules.sheafificationAdjunction
        (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).unit.app P' =
      (PresheafOfModules.sheafificationAdjunction
          (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).unit.app P ≫
        ((PresheafOfModules.sheafification (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).map a).val :=
  (PresheafOfModules.sheafificationAdjunction (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).unit.naturality a

/-- **The comparison isomorphism of Tag 05NA is natural in both presheaves of modules.** -/
lemma tensorSheafifyIso_hom_naturality {P P' Q Q' : PresheafOfModules.{w} (ringPresheaf 𝒪)}
    (a : P ⟶ P') (b : Q ⟶ Q') :
    (PresheafOfModules.sheafification (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).map (a ⊗ₘ b) ≫
        (tensorSheafifyIso 𝒪 h𝒪 P' Q').hom =
      (tensorSheafifyIso 𝒪 h𝒪 P Q).hom ≫
        (PresheafOfModules.sheafification (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).map
          (((PresheafOfModules.sheafification (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).map a).val ⊗ₘ
            ((PresheafOfModules.sheafification (R := commRingSheaf J 𝒪 h𝒪) (𝟙 _)).map b).val) := by
  rw [tensorSheafifyIso_hom_eq, tensorSheafifyIso_hom_eq]
  refine DCAG.SheafOfModules.map_comp_congr_comp _ ?_
  rw [MonoidalCategory.tensorHom_comp_tensorHom, sheafificationUnit_naturality,
    sheafificationUnit_naturality]
  exact (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm

end Spelling

end DCAG.SheafOfModules.TensorSheafification

/-! ## Base change of a tensor product is natural -/

namespace DCAG.Sheaves.RingedToposModules

universe w v u

section ExtendScalarsNat

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))

/-- **Extension of scalars commutes with sheafification, naturally.** The comparison
`(A₂ ⊗_{p,A₁} P)^# ≅ A₂ ⊗_{A₁} P^#` of
`DCAG.Sheaves.RingedToposModules.extendScalarsSheafifyIso` is natural in `P`, because it is the
sheafification of the change-of-rings image of a sheafification unit. -/
lemma extendScalarsSheafifyIso_hom_naturality
    {P Q : PresheafOfModules.{w} (ringPresheaf A₁)} (m : P ⟶ Q) :
    (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
          ((changeOfRings θ).map m) ≫ (extendScalarsSheafifyIso θ h₁ h₂ Q).hom =
      (extendScalarsSheafifyIso θ h₁ h₂ P).hom ≫
        (extendScalars J θ h₁ h₂).map
          ((PresheafOfModules.sheafification (R := commRingSheaf J A₁ h₁) (𝟙 _)).map m) := by
  exact DCAG.SheafOfModules.map_comp_congr_comp _ (DCAG.SheafOfModules.map_comp_congr_comp _
    ((PresheafOfModules.sheafificationAdjunction
      (R := commRingSheaf J A₁ h₁) (𝟙 _)).unit.naturality m))

/-- Base change of a tensor product, with its two comparisons between the sealed sheafification
inside the tensor product sheaf and Mathlib's written through
`DCAG.SheafOfModules.Tensor.sheafificationIso`. -/
private lemma extendScalarsTensorIso_hom_eq_sheafificationIso
    (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) :
    (extendScalarsTensorIso θ h₁ h₂ F G).hom =
      (extendScalars J θ h₁ h₂).map ((DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).inv.app
            (PresheafOfModules.tensorObj F.val G.val)) ≫
        (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val)).inv ≫
        (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
          (changeOfRingsTensorObjIso θ F.val G.val).hom ≫
        (DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso A₂ h₂
          ((changeOfRings θ).obj F.val) ((changeOfRings θ).obj G.val)).hom ≫
        (DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).hom.app
            ((SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
                PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)).obj
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                ((changeOfRings θ).obj F.val)) ⊗
              (SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
                PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)).obj
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                ((changeOfRings θ).obj G.val)) : PresheafOfModules.{w} (ringPresheaf A₂)) := by
  rw [DCAG.SheafOfModules.Tensor.sheafificationIso_eq_eqToIso,
    DCAG.SheafOfModules.Tensor.sheafificationIso_eq_eqToIso]
  rfl

/-- **The two sheafification legs of base change of a tensor product cancel.** Base change of a
tensor product is by construction the sheafification comparison for extension of scalars read
backwards, then the presheaf-level base change of Tag 03CU, then the comparison of Tag 05NA,
entered and left through the comparison `DCAG.SheafOfModules.Tensor.sheafificationIso` of
Mathlib's sheafification with the sealed one inside the tensor product sheaf; so precomposing it
with the sheafification comparison and the first of those comparisons leaves the last three
factors, each of which has a formula on local sections.

This is the form in which the section formula below uses the definition: it is the only place
the inverse of the first leg occurs, and here it is cancelled rather than computed.

The `_cancelInv` suffix distinguishes this from
`DCAG.Sheaves.RingedToposModules.extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom`
of `library/Preliminaries/ModulesOnSites/Sheaf/ExtendScalarsTensorValue.lean`, which states the
same equality and was proved independently downstream. The duplicate is deliberate and not a
shadow: that module imports this one, so the two cannot be merged by an import, and whichever is
retired should be the downstream copy. -/
lemma extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom_cancelInv
    (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) :
    (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val)).hom ≫
        (extendScalars J θ h₁ h₂).map ((DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).hom.app
            (PresheafOfModules.tensorObj F.val G.val)) ≫
        (extendScalarsTensorIso θ h₁ h₂ F G).hom =
      (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
          (changeOfRingsTensorObjIso θ F.val G.val).hom ≫
        (DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso A₂ h₂
          ((changeOfRings θ).obj F.val) ((changeOfRings θ).obj G.val)).hom ≫
        (DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).hom.app
            ((SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
                PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)).obj
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                ((changeOfRings θ).obj F.val)) ⊗
              (SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
                PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)).obj
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                ((changeOfRings θ).obj G.val)) : PresheafOfModules.{w} (ringPresheaf A₂)) := by
  rw [extendScalarsTensorIso_hom_eq_sheafificationIso]
  exact (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc ((extendScalars J θ h₁ h₂).mapIso
    ((DCAG.SheafOfModules.Tensor.sheafificationIso
      ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).app
        (PresheafOfModules.tensorObj F.val G.val))) _)).trans (Iso.hom_inv_id_assoc _ _)

variable {F F' G G' : SheafOfModules.{w} (commRingSheaf J A₁ h₁)}

/-- **Base change of a tensor product of sheaves of modules is natural in both modules.** This
is the naturality that `DCAG.Sheaves.RingedToposModules.extendScalarsTensorIso` is missing, and
it is step 6 of the chain of Tag 03EL. The three links are the naturality of the sheafification
comparison for extension of scalars, the naturality of the presheaf-level base-change comparison
of Tag 03CU, and the naturality of the comparison of Tag 05NA; the comparisons of Mathlib's
sheafification with the sealed one at either end are natural isomorphisms. -/
lemma extendScalarsTensorIso_hom_naturality (u : F ⟶ F') (v : G ⟶ G') :
    (extendScalars J θ h₁ h₂).map
          ((DCAG.SheafOfModules.Tensor.sheafification
            ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).map
            (PresheafOfModules.tensorHom u.val v.val)) ≫
          (extendScalarsTensorIso θ h₁ h₂ F' G').hom =
      (extendScalarsTensorIso θ h₁ h₂ F G).hom ≫
        (DCAG.SheafOfModules.Tensor.sheafification
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).map
          (PresheafOfModules.tensorHom ((extendScalars J θ h₁ h₂).map u).val
            ((extendScalars J θ h₁ h₂).map v).val) := by
  have hi := DCAG.SheafOfModules.map_comp_congr_comp
    (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _))
    (changeOfRingsTensorObjIso_naturality θ u.val v.val)
  have hii := DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso_hom_naturality A₂ h₂
    ((changeOfRings θ).map u.val) ((changeOfRings θ).map v.val)
  have hmid := DCAG.SheafOfModules.square_of_inv_comp
    (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val))
    (extendScalarsSheafifyIso θ h₁ h₂ (F'.val ⊗ G'.val)) _ _
    (extendScalarsSheafifyIso_hom_naturality θ h₁ h₂ (u.val ⊗ₘ v.val))
    (DCAG.SheafOfModules.square_horiz_paste hi hii)
  rw [extendScalarsTensorIso_hom_eq_sheafificationIso,
    extendScalarsTensorIso_hom_eq_sheafificationIso]
  exact DCAG.SheafOfModules.square_conj
    (DCAG.SheafOfModules.map_comp_congr_comp (extendScalars J θ h₁ h₂)
      ((DCAG.SheafOfModules.Tensor.sheafificationIso
        ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).inv.naturality
          (PresheafOfModules.tensorHom u.val v.val)))
    hmid
    ((DCAG.SheafOfModules.Tensor.sheafificationIso
      ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).hom.naturality
        (PresheafOfModules.tensorHom ((extendScalars J θ h₁ h₂).map u).val
          ((extendScalars J θ h₁ h₂).map v).val))

end ExtendScalarsNat

end DCAG.Sheaves.RingedToposModules

/-! ## The chain of bijections of Tag 03EL -/

namespace DCAG.SheafOfModules

universe w w' v u v' u'

section Chain

variable {X : RingedTopos.{v, u, w}} {Y : RingedTopos.{v', u', w'}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w'} RingCat.{w'})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w'})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}]
  (f : RingedToposHom X Y)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w'})] [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- The inverse image of the structure sheaf of the target of a morphism of ringed topoi is a
sheaf, read as the sheaf condition on the underlying presheaf of rings of a presheaf of
commutative rings. -/
lemma isSheaf_inverseImageStructureCommRing :
    Presheaf.IsSheaf X.J (ringPresheaf (inverseImageStructureCommRing f)) :=
  (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property

/-- The tensor product of two sheaves of modules over the inverse image `f⁻¹O_D` of the structure
sheaf of the target. The source ring here is a presheaf of commutative rings with a sheaf
condition on its underlying presheaf of rings, which is the only form in which `f⁻¹O_D` is
available. -/
abbrev inverseImageTensorSheaf
    (F G : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))) :
    SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) :=
  (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨(inverseImageStructureCommRing f),
      Presheaf.isSheaf_of_isSheaf_comp _ (inverseImageStructureCommRing f)
        (forget₂ CommRingCat RingCat) (isSheaf_inverseImageStructureCommRing f)⟩).obj F).obj G)

/-- The functorial action of the tensor product over the inverse image `f⁻¹O_D` of the structure
sheaf of the target, in the spelling the chain of Tag 03EL uses. -/
abbrev inverseImageTensorSheafMap
    {A A' B B' : SheafOfModules.{w}
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))}
    (a : A ⟶ A') (b : B ⟶ B') :
    inverseImageTensorSheaf f A B ⟶ inverseImageTensorSheaf f A' B' :=
  (DCAG.SheafOfModules.Tensor.sheafification ⟨(inverseImageStructureCommRing f),
      Presheaf.isSheaf_of_isSheaf_comp _ (inverseImageStructureCommRing f)
        (forget₂ CommRingCat RingCat) (isSheaf_inverseImageStructureCommRing f)⟩).map
    (PresheafOfModules.tensorHom a.val b.val)

variable (F F' G G' : SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
  (N N' : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))

/-- **Step 1 of the chain of Tag 03EL**: `Hom_{O_C}(f^*(F ⊗ G), N) = Hom_{O_D}(F ⊗ G, f_*N)`,
the adjunction of Stacks 03D7. -/
def pullbackTensorStep1 :
    ((f.pullbackModules).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'}
        Y.O).obj F).obj G) ⟶ N) ≃
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj F).obj G ⟶
        (pushforwardModules f).obj N) :=
  (pullbackAdjPushforwardModules f).homEquiv _ N

/-- **Step 2 of the chain of Tag 03EL**: `Hom_{O_D}(F ⊗ G, f_*N) = Bilin_{O_D}(F × G, f_*N)`,
the universal property of the tensor product sheaf over `O_D`. -/
def pullbackTensorStep2 :
    (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj F).obj G ⟶
        (pushforwardModules f).obj N) ≃
      { q : moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) F ⨯
        moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) G ⟶
          moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ((pushforwardModules f).obj N) //
        IsBilinearPairing (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) q } :=
  (bilinearEquivTensorSheafHom (hA := (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).property)
    (F := F) (G := G) (N := (pushforwardModules f).obj N)).symm

/-- **Step 3 of the chain of Tag 03EL**:
`Bilin_{O_D}(F × G, f_*N) = Bilin_{f⁻¹O_D}(f⁻¹F × f⁻¹G, N|_{f⁻¹O_D})`, the step the source calls
the interesting one. -/
def pullbackTensorStep3 :
    { q : moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) F ⨯
      moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) G ⟶
        moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ((pushforwardModules f).obj N) //
      IsBilinearPairing (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) q } ≃
      { q : moduleSheaf
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom
              (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F) ⨯
          moduleSheaf
            (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
            ((inverseImageModules f.toToposHom
              (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G) ⟶
          moduleSheaf
            (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
            ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) //
        IsBilinearPairing
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) q } :=
  (inverseImageBilinearEquiv f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) F G
    ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj N)).symm

/-- **Step 4 of the chain of Tag 03EL**:
`Bilin_{f⁻¹O_D}(f⁻¹F × f⁻¹G, N|) = Hom_{f⁻¹O_D}(f⁻¹F ⊗_{f⁻¹O_D} f⁻¹G, N|)`, the universal
property of the tensor product sheaf over `f⁻¹O_D`. -/
def pullbackTensorStep4 :
    { q : moduleSheaf
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F) ⨯
        moduleSheaf
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G) ⟶
        moduleSheaf
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) //
      IsBilinearPairing
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) q } ≃
      (inverseImageTensorSheaf f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G) ⟶
        (SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) :=
  bilinearEquivTensorSheafHom (hA := isSheaf_inverseImageStructureCommRing f)
    (F := (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
    (G := (inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G)
    (N := (SheafOfModules.restrictScalars f.fSharpInverseImage).obj N)

/-- **Step 5 of the chain of Tag 03EL**:
`Hom_{f⁻¹O_D}(f⁻¹F ⊗ f⁻¹G, N|) = Hom_{O_C}(O_C ⊗_{f⁻¹O_D} (f⁻¹F ⊗ f⁻¹G), N)`, the
extension-restriction adjunction of Stacks 03CZ. -/
def pullbackTensorStep5 :
    (inverseImageTensorSheaf f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G) ⟶
        (SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) ≃
      ((extendScalarsFSharp f).obj (inverseImageTensorSheaf f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
          ((inverseImageModules f.toToposHom
            (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G)) ⟶ N) :=
  ((extendRestrictScalarsAdjunction X.J (fSharpCommRing f)
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property).homEquiv _ N).symm

/-- **Step 6 of the chain of Tag 03EL**:
`Hom_{O_C}(O_C ⊗_{f⁻¹O_D} (f⁻¹F ⊗ f⁻¹G), N) = Hom_{O_C}(f^*F ⊗_{O_C} f^*G, N)`, base change of a
tensor product. -/
def pullbackTensorStep6 :
    ((extendScalarsFSharp f).obj (inverseImageTensorSheaf f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
          ((inverseImageModules f.toToposHom
            (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G)) ⟶ N) ≃
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj ((f.pullbackModules).obj
          F)).obj
          ((f.pullbackModules).obj G) ⟶ N) :=
  Iso.homFromEquiv (extendScalarsTensorIso (fSharpCommRing f)
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
    ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
    ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G))

/-- **The chain of bijections of Tag 03EL.** Morphisms out of the pullback of a tensor product
are morphisms out of the tensor product of the pullbacks, in six steps. -/
def pullbackTensorHomEquiv :
    ((f.pullbackModules).obj
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj F).obj G) ⟶ N) ≃
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj
        ((f.pullbackModules).obj F)).obj ((f.pullbackModules).obj G) ⟶ N) :=
  (pullbackTensorStep1 f F G N).trans ((pullbackTensorStep2 f F G N).trans
    ((pullbackTensorStep3 f F G N).trans ((pullbackTensorStep4 f F G N).trans
      ((pullbackTensorStep5 f F G N).trans (pullbackTensorStep6 f F G N)))))

/-! ### Naturality of the six steps in the sheaf of values -/

variable {N N'}

/-- Step 1 is natural in the sheaf of values. -/
lemma pullbackTensorStep1_naturality
    (g : (f.pullbackModules).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'}
        Y.O).obj F).obj G) ⟶ N)
    (k : N ⟶ N') :
    pullbackTensorStep1 f F G N' (g ≫ k) =
      pullbackTensorStep1 f F G N g ≫ (pushforwardModules f).map k :=
  (pullbackAdjPushforwardModules f).homEquiv_naturality_right g k

omit [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Step 2 is natural in the sheaf of values. -/
lemma pullbackTensorStep2_naturality
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj F).obj G ⟶
        (pushforwardModules f).obj
        N)
    (k : N ⟶ N') :
    pullbackTensorStep2 f F G N' (t ≫ (pushforwardModules f).map k) =
      ⟨(pullbackTensorStep2 f F G N t).1 ≫
          (moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
            ((pushforwardModules f).map k),
        (pullbackTensorStep2 f F G N t).2.comp ((pushforwardModules f).map k)⟩ :=
  bilinearEquivTensorSheafHom_symm_naturality (hA :=
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).property) t
    ((pushforwardModules f).map k)

omit [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 3 is natural in the sheaf of values. -/
lemma pullbackTensorStep3_naturality
    (p : { q : moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) F ⨯
      moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) G ⟶
        moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ((pushforwardModules f).obj N) //
      IsBilinearPairing (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) q }) (k : N ⟶ N') :
    pullbackTensorStep3 f F G N'
        ⟨p.1 ≫
          (moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map
          ((pushforwardModules f).map k),
          p.2.comp ((pushforwardModules f).map k)⟩ =
      ⟨(pullbackTensorStep3 f F G N p).1 ≫
          (moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
            ((SheafOfModules.restrictScalars f.fSharpInverseImage).map k),
        (pullbackTensorStep3 f F G N p).2.comp
          ((SheafOfModules.restrictScalars f.fSharpInverseImage).map k)⟩ :=
  inverseImageBilinearEquiv_symm_naturality f.toToposHom
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) p
    ((SheafOfModules.restrictScalars f.fSharpInverseImage).map k)

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 4 is natural in the sheaf of values. -/
lemma pullbackTensorStep4_naturality
    (q :
      { q : moduleSheaf
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F) ⨯
        moduleSheaf
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G) ⟶
        moduleSheaf
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) //
      IsBilinearPairing
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) q })
    (k : N ⟶ N') :
    pullbackTensorStep4 f F G N'
        ⟨q.1 ≫ (moduleSheafFunctor
            (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
              ((SheafOfModules.restrictScalars f.fSharpInverseImage).map k),
          q.2.comp ((SheafOfModules.restrictScalars f.fSharpInverseImage).map k)⟩ =
      pullbackTensorStep4 f F G N q ≫
        (SheafOfModules.restrictScalars f.fSharpInverseImage).map k :=
  bilinearEquivTensorSheafHom_naturality (hA := isSheaf_inverseImageStructureCommRing f) q
    ((SheafOfModules.restrictScalars f.fSharpInverseImage).map k)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 5 is natural in the sheaf of values. -/
lemma pullbackTensorStep5_naturality
    (y : inverseImageTensorSheaf f
        ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
        ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G) ⟶
      (SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) (k : N ⟶ N') :
    pullbackTensorStep5 f F G N'
        (y ≫ (SheafOfModules.restrictScalars f.fSharpInverseImage).map k) =
      pullbackTensorStep5 f F G N y ≫ k :=
  (extendRestrictScalarsAdjunction X.J (fSharpCommRing f)
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property).homEquiv_naturality_right_symm y k

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 6 is natural in the sheaf of values. -/
lemma pullbackTensorStep6_naturality
    (z : (extendScalarsFSharp f).obj (inverseImageTensorSheaf f
        ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
        ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G)) ⟶
          N) (k : N ⟶ N') :
    pullbackTensorStep6 f F G N' (z ≫ k) = pullbackTensorStep6 f F G N z ≫ k :=
  (Category.assoc (extendScalarsTensorIso (fSharpCommRing f)
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
    ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F)
    ((inverseImageModules f.toToposHom
      (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G)).inv z k).symm

/-- **The chain of bijections of Tag 03EL is natural in the sheaf of values.** -/
lemma pullbackTensorHomEquiv_naturality
    (g : ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O))
        ⋙ f.pullbackModules).obj (F, G) ⟶ N)
    (k : N ⟶ N') :
    pullbackTensorHomEquiv f F G N' (g ≫ k) = pullbackTensorHomEquiv f F G N g ≫ k := by
  simp only [pullbackTensorHomEquiv, Equiv.trans_apply]
  rw [pullbackTensorStep1_naturality, pullbackTensorStep2_naturality,
    pullbackTensorStep3_naturality, pullbackTensorStep4_naturality,
    pullbackTensorStep5_naturality, pullbackTensorStep6_naturality]

/-! ### Naturality of the six steps in the two source modules -/

variable {F F' G G'}

/-- Step 1 is natural in the two source modules. -/
lemma pullbackTensorStep1_precomp (u : F ⟶ F') (v : G ⟶ G')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (g : (f.pullbackModules).obj (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'}
        Y.O).obj F').obj G') ⟶
        N) :
    pullbackTensorStep1 f F G N
        ((f.pullbackModules).map
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).map u).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj _).map v)) ≫ g) =
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).map u).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj _).map v) ≫
        pullbackTensorStep1 f F' G' N g :=
  (pullbackAdjPushforwardModules f).homEquiv_naturality_left _ g

omit [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] in
/-- Step 2 is natural in the two source modules. -/
lemma pullbackTensorStep2_precomp (u : F ⟶ F') (v : G ⟶ G')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (t : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj F').obj G' ⟶
      (pushforwardModules f).obj N) :
    pullbackTensorStep2 f F G N
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).map u).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj _).map v) ≫ t) =
      ⟨prod.map ((moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
            ((moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v) ≫
          (pullbackTensorStep2 f F' G' N t).1,
        (pullbackTensorStep2 f F' G' N t).2.precomp u v⟩ :=
  (congrArg (fun morphism ↦ pullbackTensorStep2 f F G N (morphism ≫ t))
    (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map Y.O u v)).trans
      (bilinearEquivTensorSheafHom_symm_precomp (hA :=
        (DCAG.SheafOfModules.Tensor.ringSheaf Y.O).property) t u v)

omit [HasWeakSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 3 is natural in the two source modules. -/
lemma pullbackTensorStep3_precomp (u : F ⟶ F') (v : G ⟶ G')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (p : { q : moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) F' ⨯
      moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) G' ⟶
        moduleSheaf (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ((pushforwardModules f).obj N) //
      IsBilinearPairing (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) q }) :
    pullbackTensorStep3 f F G N
        ⟨prod.map ((moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
            ((moduleSheafFunctor (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v) ≫
              p.1, p.2.precomp u v⟩ =
      ⟨prod.map ((moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
            ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u))
            ((moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
              ((inverseImageModules f.toToposHom
                (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v)) ≫
          (pullbackTensorStep3 f F' G' N p).1,
        (pullbackTensorStep3 f F' G' N p).2.precomp _ _⟩ :=
  inverseImageBilinearEquiv_symm_precomp f.toToposHom
    (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) u v p

omit [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 4 is natural in the two source modules. -/
lemma pullbackTensorStep4_precomp (u : F ⟶ F') (v : G ⟶ G')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (q :
      { q : moduleSheaf
      (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F') ⨯
        moduleSheaf
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G') ⟶
        moduleSheaf
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
          ((SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) //
      IsBilinearPairing
        (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) q }) :
    pullbackTensorStep4 f F G N
        ⟨prod.map ((moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
            ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u))
            ((moduleSheafFunctor
              (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))).map
              ((inverseImageModules f.toToposHom
                (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v)) ≫ q.1,
          q.2.precomp _ _⟩ =
      inverseImageTensorSheafMap f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v) ≫
        pullbackTensorStep4 f F' G' N q :=
  bilinearEquivTensorSheafHom_precomp (hA := isSheaf_inverseImageStructureCommRing f) q
    ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
    ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v)

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 5 is natural in the two source modules. -/
lemma pullbackTensorStep5_precomp (u : F ⟶ F') (v : G ⟶ G')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (y : inverseImageTensorSheaf f
        ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F')
        ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G') ⟶
      (SheafOfModules.restrictScalars f.fSharpInverseImage).obj N) :
    pullbackTensorStep5 f F G N
        (inverseImageTensorSheafMap f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
          ((inverseImageModules f.toToposHom
            (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v) ≫ y) =
      (extendScalarsFSharp f).map (inverseImageTensorSheafMap f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v)) ≫
        pullbackTensorStep5 f F' G' N y :=
  (extendRestrictScalarsAdjunction X.J (fSharpCommRing f)
    (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property).homEquiv_naturality_left_symm _ y

omit [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify Y.J AddCommGrpCat.{w'}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w'}] in
/-- Step 6 is natural in the two source modules: this is the naturality of base change of a
tensor product, read for the inverses of the comparison isomorphisms. -/
lemma pullbackTensorStep6_precomp (u : F ⟶ F') (v : G ⟶ G')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (z : (extendScalarsFSharp f).obj (inverseImageTensorSheaf f
        ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj F')
        ((inverseImageModules f.toToposHom
          (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).obj G')) ⟶ N) :
    pullbackTensorStep6 f F G N
        ((extendScalarsFSharp f).map (inverseImageTensorSheafMap f
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
          ((inverseImageModules f.toToposHom
            (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v)) ≫ z) =
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).map ((f.pullbackModules).map
          u)).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj _).map
        ((f.pullbackModules).map v)) ≫
        pullbackTensorStep6 f F' G' N z := by
  refine Eq.trans ?_ (congrArg (fun morphism ↦
    morphism ≫ pullbackTensorStep6 f F' G' N z)
      (DCAG.SheafOfModules.Tensor.sheafTensor_uncurry_map X.O
        ((f.pullbackModules).map u) ((f.pullbackModules).map v)).symm)
  exact ((Category.assoc _ _ _).symm.trans
      (congrArg (fun m ↦ m ≫ z) (inv_square_of_hom_square _ _
        (extendScalarsTensorIso_hom_naturality (fSharpCommRing f)
          (inverseImageRingSheaf f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).property
          (DCAG.SheafOfModules.Tensor.ringSheaf X.O).property
          ((inverseImageModules f.toToposHom (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map u)
          ((inverseImageModules f.toToposHom
            (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)).map v))))).trans
    (Category.assoc _ _ _)

/-- **The chain of bijections of Tag 03EL is natural in the two source modules.** -/
lemma pullbackTensorHomEquiv_precomp (u : F ⟶ F') (v : G ⟶ G')
    (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (g : ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O))
        ⋙ f.pullbackModules).obj (F', G') ⟶ N) :
    pullbackTensorHomEquiv f F G N
        ((f.pullbackModules).map
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).map u).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj _).map v)) ≫ g) =
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).map ((f.pullbackModules).map
          u)).app _ ≫
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj _).map
        ((f.pullbackModules).map v)) ≫
        pullbackTensorHomEquiv f F' G' N g := by
  simp only [pullbackTensorHomEquiv, Equiv.trans_apply]
  rw [pullbackTensorStep1_precomp, pullbackTensorStep2_precomp, pullbackTensorStep3_precomp,
    pullbackTensorStep4_precomp, pullbackTensorStep5_precomp, pullbackTensorStep6_precomp]

/-! ### Tag 03EL -/

/-- The inverse of the chain of bijections of Tag 03EL is natural in the sheaf of values. -/
lemma pullbackTensorHomEquiv_symm_naturality
    (F G : SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O))
    (g : (Functor.prod (f.pullbackModules) (f.pullbackModules) ⋙
      (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O))).obj (F,
          G) ⟶ N) (k : N ⟶
          N') :
    (pullbackTensorHomEquiv f F G N').symm (g ≫ k) =
      (pullbackTensorHomEquiv f F G N).symm g ≫ k :=
  (pullbackTensorHomEquiv f F G N').injective (by
    rw [Equiv.apply_symm_apply, pullbackTensorHomEquiv_naturality, Equiv.apply_symm_apply])

/-- The inverse of the chain of bijections of Tag 03EL is natural in the two source modules. -/
lemma pullbackTensorHomEquiv_symm_precomp
    {F F' G G' : SheafOfModules.{w'} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)}
    (u : F ⟶ F') (v : G ⟶ G') (N : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))
    (g : ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj
      ((f.pullbackModules).obj F')).obj ((f.pullbackModules).obj G') ⟶ N) :
    (pullbackTensorHomEquiv f F G N).symm
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).map
          ((f.pullbackModules).map u)).app ((f.pullbackModules).obj G) ≫
            ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj
              ((f.pullbackModules).obj F')).map ((f.pullbackModules).map v)) ≫ g) =
      (f.pullbackModules).map
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).map u).app G ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O).obj F').map v) ≫
        (pullbackTensorHomEquiv f F' G' N).symm g :=
  (Equiv.symm_apply_eq (pullbackTensorHomEquiv f F G N)).2
    ((congrArg (fun morphism ↦
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).map
        ((f.pullbackModules).map u)).app ((f.pullbackModules).obj G) ≫
          ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O).obj
            ((f.pullbackModules).obj F')).map ((f.pullbackModules).map v)) ≫ morphism)
      (Equiv.apply_symm_apply (pullbackTensorHomEquiv f F' G' N) g).symm).trans
        (pullbackTensorHomEquiv_precomp f u v N
          ((pullbackTensorHomEquiv f F' G' N).symm g)).symm)

/-- **Stacks 03EL.** For a morphism of ringed topoi
`(f, f♯) : (Sh(C), O_C) ⟶ (Sh(D), O_D)`, the pullback of a tensor product of sheaves of
`O_D`-modules is the tensor product of their pullbacks,

`f^*(F ⊗_{O_D} G) ≅ f^*F ⊗_{O_C} f^*G`,

naturally in `F` and in `G`. The comparison is the one determined by the chain of bijections
`DCAG.SheafOfModules.pullbackTensorHomEquiv`, whose naturality in the sheaf of values turns it
into a morphism of sheaves of modules and whose naturality in `F` and `G` makes that morphism a
natural transformation. -/
@[stacks 03EL, sga "4 IV 13.4" "special case"]
def pullbackTensorIso :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u', v', w', w', w'} Y.O)) ⋙
        f.pullbackModules ≅
      Functor.prod (f.pullbackModules) (f.pullbackModules) ⋙
        (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, v, w, w, w} X.O)) :=
  Functor.natIsoOfHomEquiv (fun FG N ↦ (pullbackTensorHomEquiv f FG.1 FG.2 N).symm)
    (fun FG _ _ k g ↦ pullbackTensorHomEquiv_symm_naturality f FG.1 FG.2 g k)
    (fun uv N g ↦ by
      obtain ⟨u, v⟩ := uv
      exact pullbackTensorHomEquiv_symm_precomp f u v N g)

end Chain

end DCAG.SheafOfModules

end
