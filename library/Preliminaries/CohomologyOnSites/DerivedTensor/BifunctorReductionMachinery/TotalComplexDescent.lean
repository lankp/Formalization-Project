/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/BifunctorReductionMachinery/
TotalComplexDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs divided; docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.DerivedCategories.MapBifunctorReg
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget

/-!
# Total tensor complex and descent to the homotopy category

The tensor bifunctor on complexes of `O`-modules; for an additive bifunctor `F` and a complex `G`,
the functor of homotopy categories given by `Tot(F(G, -))`, and the map `Ψcoch` that `Tot(F(G, -))`
induces on cochains.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

noncomputable section

universe u v w

/-- Tensoring presheaves of modules over a presheaf of commutative rings is additive
(bilinear on morphisms) in each variable: the tensor product, the whiskerings and the
addition of morphisms are all computed objectwise in `ModuleCat (R₀.obj X)`, which is
`MonoidalPreadditive`. -/
instance presheafOfModules_monoidalPreadditive {C : Type*} [Category C]
    (R₀ : Cᵒᵖ ⥤ CommRingCat) :
    MonoidalPreadditive (PresheafOfModules (R₀ ⋙ forget₂ CommRingCat RingCat)) where
  whiskerLeft_zero := by
    intros
    ext1 X
    simp only [PresheafOfModulesOfCommRing.whiskerLeft_app, PresheafOfModules.zero_app,
      MonoidalPreadditive.whiskerLeft_zero]
    rfl
  zero_whiskerRight := by
    intros
    ext1 X
    simp only [PresheafOfModulesOfCommRing.whiskerRight_app, PresheafOfModules.zero_app,
      MonoidalPreadditive.zero_whiskerRight]
    rfl
  whiskerLeft_add f g := by
    ext1 X
    simp only [PresheafOfModulesOfCommRing.whiskerLeft_app, PresheafOfModules.add_app,
      MonoidalPreadditive.whiskerLeft_add]
    rfl
  add_whiskerRight f g := by
    ext1 X
    simp only [PresheafOfModulesOfCommRing.whiskerRight_app, PresheafOfModules.add_app,
      MonoidalPreadditive.add_whiskerRight]
    rfl

namespace DCAG.SheafOfModules.Tensor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w})
  [HasWeakSheafify J AddCommGrpCat] [J.WEqualsLocallyBijective AddCommGrpCat]

variable [HasBinaryBiproducts (SheafOfModules (ringSheaf R))]

/-- **The total tensor complex `Tot(K₁^• ⊗_O K₂^•)` exists.**  Its degree `n` part is the
coproduct of `K₁^p ⊗_O K₂^q` over the pairs with `p + q = n`, a coproduct indexed by a small
type, and `Mod(O)` has all small colimits because presheaves of modules do and sheafification
is a left adjoint. -/
instance hasMapBifunctor_sheafTensor
    (K₁ K₂ : CochainComplex (SheafOfModules (ringSheaf R)) ℤ) :
    HomologicalComplex.HasMapBifunctorReg K₁ K₂ (sheafTensor R) (ComplexShape.up ℤ) := by
  have : HasColimitsOfSize.{0, 0} (PresheafOfModules (ringSheaf R).obj) := inferInstance
  have : HasColimitsOfSize.{0, 0} (SheafOfModules (ringSheaf R)) := inferInstance
  exact fun _ ↦ (HasColimitsOfSize.has_colimits_of_shape _).has_colimit _

/-- **Definitions 3 and 4.**  `Tot(- ⊗_O -)`, the bifunctor on cochain complexes
sending `(K₁^•, K₂^•)` to the total complex `Tot(K₁^• ⊗_O K₂^•)` of the tensor
double complex (Koszul sign convention).  This is `Functor.map₂HomologicalComplexReg`
applied to `sheafTensor`: Mathlib's `Functor.map₂HomologicalComplex`, with objects and
morphisms whose kernel reducibility hints are regular, so that the kernel compares two
spellings of a value argument by argument instead of evaluating `sheafTensor`.  The instance
arguments are the additivity of `⊗_O` in each variable and the countable direct sums needed to
form the total complexes; all three are discharged by `sheafTensor_additive`,
`sheafTensor_obj_additive` and `hasMapBifunctor_sheafTensor` above. -/
def tensorComplex
    [(sheafTensor.{_, _, _, w, w} R).Additive]
    [∀ X, ((sheafTensor.{_, _, _, w, w} R).obj X).Additive]
    [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules (ringSheaf R)) (ComplexShape.up ℤ)),
        K₁.HasMapBifunctorReg K₂ (sheafTensor R) (ComplexShape.up ℤ)] :
    HomologicalComplex (SheafOfModules (ringSheaf R)) (ComplexShape.up ℤ) ⥤
      HomologicalComplex (SheafOfModules (ringSheaf R)) (ComplexShape.up ℤ) ⥤
        HomologicalComplex (SheafOfModules (ringSheaf R)) (ComplexShape.up ℤ) :=
  (sheafTensor R).map₂HomologicalComplexReg (ComplexShape.up ℤ) (ComplexShape.up ℤ)
    (ComplexShape.up ℤ)

/-!
## The functor of homotopy categories given by a bifunctor and a complex

For an additive bifunctor `F : A ⥤ B ⥤ D` and a complex `G`, the functors `Tot(F(G, -))` and
`Tot(F(-, G))` are additive, preserve homotopies and commute with the shift; so they give functors
of homotopy categories, `bifunctorPhi` and `bifunctorPhiR`, which are triangulated
[Stacks, Tag 0G6E].
-/

namespace Reduction

attribute [local implicit_reducible] Functor.map₂HomologicalComplex

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Preadditive A] [Preadditive B] [Preadditive D]
  [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The functor `Tot(F(G, -))` is additive. -/
lemma map₂HomologicalComplex_obj_additive
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) :
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).obj G).Additive := by
  constructor
  intro K L f g
  apply HomologicalComplex.hom_ext
  intro j
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  change G.ιMapBifunctor K F (ComplexShape.up ℤ) i₁ i₂ j h ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 G) (f + g) F (ComplexShape.up ℤ)).f j
    = G.ιMapBifunctor K F (ComplexShape.up ℤ) i₁ i₂ j h ≫
      (HomologicalComplex.mapBifunctorMap (𝟙 G) f F (ComplexShape.up ℤ)
        + HomologicalComplex.mapBifunctorMap (𝟙 G) g F (ComplexShape.up ℤ)).f j
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add,
    HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.add_f_apply,
    Functor.map_add]
  simp only [Preadditive.comp_add, Preadditive.add_comp]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The functor `Tot(F(-, G))` is additive. -/
lemma map₂HomologicalComplex_flip_obj_additive
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex B (ComplexShape.up ℤ)) :
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
      (ComplexShape.up ℤ)).flip.obj G).Additive := by
  constructor
  intro K L f g
  apply HomologicalComplex.hom_ext
  intro j
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro i₁ i₂ h
  change K.ιMapBifunctor G F (ComplexShape.up ℤ) i₁ i₂ j h ≫
      (HomologicalComplex.mapBifunctorMap (f + g) (𝟙 G) F (ComplexShape.up ℤ)).f j
    = K.ιMapBifunctor G F (ComplexShape.up ℤ) i₁ i₂ j h ≫
      (HomologicalComplex.mapBifunctorMap f (𝟙 G) F (ComplexShape.up ℤ)
        + HomologicalComplex.mapBifunctorMap g (𝟙 G) F (ComplexShape.up ℤ)).f j
  rw [HomologicalComplex.add_f_apply, Preadditive.comp_add,
    HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.ι_mapBifunctorMap,
    HomologicalComplex.ι_mapBifunctorMap, HomologicalComplex.add_f_apply,
    Functor.map_add]
  simp only [NatTrans.app_add, Preadditive.add_comp]

/-- The functor `K(B) ⥤ K(D)` given by `Tot(F(G, -))`. -/
noncomputable def bifunctorPhi
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) :
    HomotopyCategory B (ComplexShape.up ℤ) ⥤ HomotopyCategory D (ComplexShape.up ℤ) :=
  haveI := map₂HomologicalComplex_obj_additive F G
  CategoryTheory.Quotient.lift (homotopic B (ComplexShape.up ℤ))
    ((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G ⋙ HomotopyCategory.quotient D (ComplexShape.up ℤ))
    (by
      rintro x y f₁ f₂ ⟨hfg⟩
      dsimp
      rw [HomotopyCategory.eq_of_homotopy]
      exact HomologicalComplex.mapBifunctorMapHomotopy₂ (𝟙 G) hfg F (ComplexShape.up ℤ))

/-- `bifunctorPhi F G` after the quotient functor is the quotient functor after `Tot(F(G, -))`. -/
noncomputable def bifunctorPhiFactors
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) :
    HomotopyCategory.quotient B (ComplexShape.up ℤ) ⋙ bifunctorPhi F G ≅
      (F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G ⋙ HomotopyCategory.quotient D (ComplexShape.up ℤ) :=
  haveI := map₂HomologicalComplex_obj_additive F G
  Quotient.lift.isLift _ _ _

/-- `bifunctorPhi F G` is additive. -/
instance bifunctorPhi_additive
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) :
    (bifunctorPhi F G).Additive := by
  have := map₂HomologicalComplex_obj_additive F G
  have : (HomotopyCategory.quotient B (ComplexShape.up ℤ) ⋙ bifunctorPhi F G).Additive :=
    Functor.additive_of_iso (bifunctorPhiFactors F G).symm
  exact Functor.additive_of_full_essSurj_comp
    (HomotopyCategory.quotient B (ComplexShape.up ℤ)) _

/-- `bifunctorPhi F G` commutes with the shift, as `Tot(F(G, -))` does ([Stacks, Tag 0FLG]). -/
@[reducible]
noncomputable def bifunctorXi
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) :
    (bifunctorPhi F G).CommShift ℤ :=
  haveI := map₂HomologicalComplex_obj_additive F G
  Quotient.liftCommShift _ _ _ _

/-- The cochain `Tot(F(G, X)) → Tot(F(G, Y))` given by a cochain `z : X → Y` of degree `n`: on the
summand of degrees `p` and `q` it is `(-1) ^ (n * p)` times `F(Gᵖ, z)`. -/
noncomputable def Ψcoch
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {X Y : CochainComplex B ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) :
    CochainComplex.HomComplex.Cochain
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G).obj X)
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G).obj Y) n :=
  CochainComplex.HomComplex.Cochain.mk fun a a' h =>
    G.mapBifunctorDesc (K₂ := X) (c := ComplexShape.up ℤ) fun p q hpq =>
      (n * p).negOnePow •
        ((F.obj (G.X p)).map (z.v q (q + n) (by lia)) ≫
          G.ιMapBifunctor Y F (ComplexShape.up ℤ) p (q + n) a'
            (by have : p + q = a := hpq; change p + (q + n) = a'; lia))

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The value of `Ψcoch z` on the summand of degrees `p` and `q`. -/
lemma Ψcoch_v
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {X Y : CochainComplex B ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) (a a' : ℤ) (h : a + n = a')
    (p q : ℤ) (hpq : p + q = a) :
    G.ιMapBifunctor X F (ComplexShape.up ℤ) p q a hpq ≫ (Ψcoch F G z).v a a' h =
      (n * p).negOnePow •
        ((F.obj (G.X p)).map (z.v q (q + n) (by lia)) ≫
          G.ιMapBifunctor Y F (ComplexShape.up ℤ) p (q + n) a'
            (by change p + (q + n) = a'; lia)) := by
  simp only [Ψcoch, CochainComplex.HomComplex.Cochain.mk_v]
  rw [G.ι_mapBifunctorDesc]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- Two ways of writing the target index of a morphism followed by `ιMapBifunctor` agree. -/
private lemma map_comp_ιMapBifunctor_congr
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) (Y : CochainComplex B ℤ) {X' : B} {c : ℤ}
    (f : ∀ r, c = r → (X' ⟶ Y.X r)) (p a' r r' : ℤ) (hr : c = r) (hr' : c = r')
    (hι : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, r) = a')
    (hι' : (ComplexShape.up ℤ).π (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, r') = a') :
    (F.obj (G.X p)).map (f r hr) ≫ G.ιMapBifunctor Y F (ComplexShape.up ℤ) p r a' hι =
      (F.obj (G.X p)).map (f r' hr') ≫ G.ιMapBifunctor Y F (ComplexShape.up ℤ) p r' a' hι' := by
  subst hr hr'
  rfl

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- Cochains of `Tot(F(G, -))` are equal if they agree after each `ιMapBifunctor`. -/
private lemma cochain_ext_of_ιMapBifunctor_comp
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) {X Y : CochainComplex B ℤ} {n : ℤ}
    {z z' : CochainComplex.HomComplex.Cochain
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G).obj X)
      (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
        (ComplexShape.up ℤ)).obj G).obj Y) n}
    (h : ∀ (a a' : ℤ) (h : a + n = a') (p q : ℤ) (hpq : p + q = a),
      G.ιMapBifunctor X F (ComplexShape.up ℤ) p q a hpq ≫ z.v a a' h =
        G.ιMapBifunctor X F (ComplexShape.up ℤ) p q a hpq ≫ z'.v a a' h) :
    z = z' := by
  refine CochainComplex.HomComplex.Cochain.ext _ _ fun a a' ha ↦ ?_
  exact HomologicalComplex.mapBifunctor.hom_ext fun p q hpq ↦ h a a' ha p q hpq

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `Ψcoch` is additive. -/
lemma Ψcoch_add
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) {X Y : CochainComplex B ℤ} {n : ℤ}
    (z₁ z₂ : CochainComplex.HomComplex.Cochain X Y n) :
    Ψcoch F G (z₁ + z₂) = Ψcoch F G z₁ + Ψcoch F G z₂ := by
  refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h p q hpq ↦ ?_
  rw [CochainComplex.HomComplex.Cochain.add_v, Preadditive.comp_add, Ψcoch_v F G _ a a' h p q hpq,
    Ψcoch_v F G _ a a' h p q hpq, Ψcoch_v F G _ a a' h p q hpq,
    CochainComplex.HomComplex.Cochain.add_v, Functor.map_add, Preadditive.add_comp, smul_add]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `Ψcoch` takes the cochain of a morphism `f` to that of its image. -/
lemma Ψcoch_ofHom
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {X Y : CochainComplex B ℤ} (f : X ⟶ Y) :
    Ψcoch F G (CochainComplex.HomComplex.Cochain.ofHom f) =
      CochainComplex.HomComplex.Cochain.ofHom
        (((F.map₂HomologicalComplex (ComplexShape.up ℤ) (ComplexShape.up ℤ)
          (ComplexShape.up ℤ)).obj G).map f) := by
  refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h p q hpq ↦ ?_
  obtain rfl : a = a' := by lia
  rw [Ψcoch_v F G _ a a h p q hpq, zero_mul, Int.negOnePow_zero, one_smul,
    map_comp_ιMapBifunctor_congr F G Y
      (fun r hr ↦ (CochainComplex.HomComplex.Cochain.ofHom f).v q r hr) p a (q + 0) q
      (by lia) (by lia) _ (by simpa using hpq),
    CochainComplex.HomComplex.Cochain.ofHom_v, CochainComplex.HomComplex.Cochain.ofHom_v,
    Functor.map₂HomologicalComplex_obj_map, HomologicalComplex.ι_mapBifunctorMap]
  simp

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `Ψcoch` commutes with composition. -/
lemma Ψcoch_comp
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {X Y Z : CochainComplex B ℤ} {n₁ n₂ n₁₂ : ℤ}
    (z₁ : CochainComplex.HomComplex.Cochain X Y n₁)
    (z₂ : CochainComplex.HomComplex.Cochain Y Z n₂) (h : n₁ + n₂ = n₁₂) :
    Ψcoch F G (z₁.comp z₂ h) = (Ψcoch F G z₁).comp (Ψcoch F G z₂) h := by
  refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h' p q hpq ↦ ?_
  have hsign : (n₁ * p).negOnePow * (n₂ * p).negOnePow = (n₁₂ * p).negOnePow := by
    rw [← Int.negOnePow_add, ← add_mul, h]
  rw [Ψcoch_v F G (z₁.comp z₂ h) a a' h' p q hpq,
    CochainComplex.HomComplex.Cochain.comp_v z₁ z₂ h q (q + n₁) (q + n₁₂) rfl (by lia),
    CochainComplex.HomComplex.Cochain.comp_v (Ψcoch F G z₁) (Ψcoch F G z₂) h
      a (a + n₁) a' rfl (by lia),
    ← Category.assoc, Ψcoch_v F G z₁ a (a + n₁) rfl p q hpq, Linear.units_smul_comp,
    Category.assoc, Ψcoch_v F G z₂ (a + n₁) a' (by lia) p (q + n₁) (by lia),
    Linear.comp_units_smul, smul_smul, hsign,
    map_comp_ιMapBifunctor_congr F G Z (fun r hr ↦ z₂.v (q + n₁) r hr) p a'
      (q + n₁ + n₂) (q + n₁₂) rfl (by lia) (by simp; lia) (by simp; lia),
    Functor.map_comp, Category.assoc]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The differential of the total complex of `F(K₁, K₂)` on the summand of degrees `p` and `q`. -/
lemma ιMapBifunctor_comp_d
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (K₁ : CochainComplex A ℤ) (K₂ : CochainComplex B ℤ) (p q p' q' j j' : ℤ) (hj : p + q = j)
    (hp : p + 1 = p') (hq : q + 1 = q') (h₁ : p' + q = j') (h₂ : p + q' = j') :
    HomologicalComplex.ιMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) p q j hj ≫
        (HomologicalComplex.mapBifunctor K₁ K₂ F (ComplexShape.up ℤ)).d j j' =
      (F.map (K₁.d p p')).app (K₂.X q) ≫
          HomologicalComplex.ιMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) p' q j' h₁ +
        p.negOnePow • ((F.obj (K₁.X p)).map (K₂.d q q') ≫
          HomologicalComplex.ιMapBifunctor K₁ K₂ F (ComplexShape.up ℤ) p q' j' h₂) := by
  subst hp hq
  rw [HomologicalComplex.mapBifunctor.d_eq, Preadditive.comp_add,
    HomologicalComplex.mapBifunctor.ι_D₁, HomologicalComplex.mapBifunctor.ι_D₂,
    HomologicalComplex.mapBifunctor.d₁_eq K₁ K₂ F (ComplexShape.up ℤ) (i₁ := p)
      (i₁' := p + 1) (by simp) q j' h₁,
    HomologicalComplex.mapBifunctor.d₂_eq K₁ K₂ F (ComplexShape.up ℤ) p (i₂ := q)
      (i₂' := q + 1) (by simp) j' h₂,
    show (ComplexShape.up ℤ).ε₁ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q) = 1 from rfl,
    show (ComplexShape.up ℤ).ε₂ (ComplexShape.up ℤ) (ComplexShape.up ℤ) (p, q)
        = p.negOnePow from ComplexShape.ε_up_ℤ p, one_smul]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The value of `Ψcoch z` followed by the differential, on the summand of degrees `p` and `q`. -/
private lemma ι_Ψcoch_v_comp_d
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) {X Y : CochainComplex B ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) (a b a' p q : ℤ) (h : a + n = b)
    (h' : b + 1 = a') (hpq : p + q = a) :
    G.ιMapBifunctor X F (ComplexShape.up ℤ) p q a hpq ≫ (Ψcoch F G z).v a b h ≫
        (G.mapBifunctor Y F (ComplexShape.up ℤ)).d b a' =
      (n * p).negOnePow • ((F.map (G.d p (p + 1))).app (X.X q) ≫
          (F.obj (G.X (p + 1))).map (z.v q (q + n) rfl) ≫
            G.ιMapBifunctor Y F (ComplexShape.up ℤ) (p + 1) (q + n) a' (by simp; lia)) +
        ((n + 1) * p).negOnePow •
          ((F.obj (G.X p)).map (z.v q (q + n) rfl ≫ Y.d (q + n) (q + (n + 1))) ≫
            G.ιMapBifunctor Y F (ComplexShape.up ℤ) p (q + (n + 1)) a' (by simp; lia)) := by
  rw [← Category.assoc, Ψcoch_v F G z a b h p q hpq, Linear.units_smul_comp, Category.assoc,
    ιMapBifunctor_comp_d F G Y p (q + n) (p + 1) (q + (n + 1)) b a' (by lia) rfl (by ring)
      (by lia) (by lia),
    Preadditive.comp_add, Linear.comp_units_smul, smul_add, smul_smul, ← Int.negOnePow_add,
    NatTrans.naturality_assoc, Functor.map_comp, Category.assoc, add_mul, one_mul]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- The differential followed by the value of `Ψcoch z`, on the summand of degrees `p` and `q`. -/
private lemma ι_comp_d_Ψcoch_v
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ)) {X Y : CochainComplex B ℤ} {n : ℤ}
    (z : CochainComplex.HomComplex.Cochain X Y n) (a a' p q : ℤ) (h : a + 1 + n = a')
    (hpq : p + q = a) :
    G.ιMapBifunctor X F (ComplexShape.up ℤ) p q a hpq ≫
        (G.mapBifunctor X F (ComplexShape.up ℤ)).d a (a + 1) ≫ (Ψcoch F G z).v (a + 1) a' h =
      (n * (p + 1)).negOnePow • ((F.map (G.d p (p + 1))).app (X.X q) ≫
          (F.obj (G.X (p + 1))).map (z.v q (q + n) rfl) ≫
            G.ιMapBifunctor Y F (ComplexShape.up ℤ) (p + 1) (q + n) a' (by simp; lia)) +
        ((n + 1) * p).negOnePow •
          ((F.obj (G.X p)).map (X.d q (q + 1) ≫ z.v (q + 1) (q + (n + 1)) (by ring)) ≫
            G.ιMapBifunctor Y F (ComplexShape.up ℤ) p (q + (n + 1)) a' (by simp; lia)) := by
  rw [← Category.assoc, ιMapBifunctor_comp_d F G X p q (p + 1) (q + 1) a (a + 1) hpq rfl rfl
      (by lia) (by lia),
    Preadditive.add_comp, Category.assoc, Ψcoch_v F G z (a + 1) a' h (p + 1) q (by lia),
    Linear.comp_units_smul, Linear.units_smul_comp, Category.assoc,
    Ψcoch_v F G z (a + 1) a' h p (q + 1) (by lia), Linear.comp_units_smul, smul_smul,
    ← Int.negOnePow_add,
    map_comp_ιMapBifunctor_congr F G Y (fun r hr ↦ z.v (q + 1) r hr) p a'
      (q + 1 + n) (q + (n + 1)) rfl (by ring) (by simp; lia) (by simp; lia),
    Functor.map_comp, Category.assoc, show p + n * p = (n + 1) * p by ring]

omit [HasZeroObject A] [HasZeroObject B] [HasZeroObject D]
  [HasBinaryBiproducts A] [HasBinaryBiproducts B] [HasBinaryBiproducts D] in
/-- `Ψcoch` commutes with the differential of cochains. -/
lemma Ψcoch_δ
    (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
        (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
        K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]
    (G : HomologicalComplex A (ComplexShape.up ℤ))
    {X Y : CochainComplex B ℤ} (n m : ℤ)
    (z : CochainComplex.HomComplex.Cochain X Y n) :
    CochainComplex.HomComplex.δ n m (Ψcoch F G z) =
      Ψcoch F G (CochainComplex.HomComplex.δ n m z) := by
  by_cases hnm : n + 1 = m
  · subst hnm
    refine cochain_ext_of_ιMapBifunctor_comp F G fun a a' h p q hpq ↦ ?_
    have hsign : (n + 1).negOnePow * (n * (p + 1)).negOnePow = -(n * p).negOnePow := by
      rw [← Int.negOnePow_add, show (n + 1) + n * (p + 1) = (n * p) + (2 * n + 1) by ring,
        Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul]
      simp
    rw [CochainComplex.HomComplex.δ_v n (n + 1) rfl _ a a' h (a' - 1) (a + 1) (by ring) (by ring),
      Preadditive.comp_add, Linear.comp_units_smul]
    refine (congrArg₂ (fun (u v : (F.obj (G.X p)).obj (X.X q) ⟶
        (G.mapBifunctor Y F (ComplexShape.up ℤ)).X a') ↦ u + (n + 1).negOnePow • v)
      (ι_Ψcoch_v_comp_d F G z a (a' - 1) a' p q (by lia) (by lia) hpq)
      (ι_comp_d_Ψcoch_v F G z a a' p q (by lia) hpq)).trans ?_
    rw [Ψcoch_v F G _ a a' h p q hpq,
      CochainComplex.HomComplex.δ_v n (n + 1) rfl z q (q + (n + 1)) rfl
        (q + n) (q + 1) (by ring) rfl,
      Functor.map_add, Functor.map_units_smul, Preadditive.add_comp, Linear.units_smul_comp,
      smul_add, smul_add, smul_smul, smul_smul, smul_smul, hsign, Units.neg_smul,
      mul_comm ((n + 1) * p).negOnePow]
    abel
  · rw [CochainComplex.HomComplex.δ_shape n m hnm, CochainComplex.HomComplex.δ_shape n m hnm]
    exact (map_zero (AddMonoidHom.mk' (Ψcoch F G) (Ψcoch_add F G))).symm

end Reduction

end DCAG.SheafOfModules.Tensor

end
