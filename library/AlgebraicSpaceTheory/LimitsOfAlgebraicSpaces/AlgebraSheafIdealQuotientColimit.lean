/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/AlgebraSheafIdealQuotientColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AlgebraSheafIdealQuotientLift
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteAlgebraSurjectiveSystem

/-!
# The colimit of a filtered system of quotients of an algebra sheaf by sheaves of ideals

Let `F` be an algebraic space, `ℬ` a sheaf of commutative `𝒪_F`-algebras on its small étale site and
`ℐ_p` a family of sheaves of ideals of `ℬ` growing along a filtered index. A morphism `f : ℬ ⟶ 𝒜`
that kills every `ℐ_p` makes `𝒜` the vertex of a cocone over the `ℬ/ℐ_p`. The cocone is a colimit if
and only if `f` is locally surjective and every section in its kernel lies locally in some `ℐ_p`.

## Main definitions

* `DCAG.Sites.isColimitISupQuotientCocone`: for a filtered family of sheaves of ideals the
  objectwise quotient by the supremum is the colimit of the objectwise quotients.

## Main results

* `DCAG.SheafifyColimit.nonempty_isColimit_sheafifyCocone_iff`: the sheafification of a cocone of
  presheaves with a sheaf as vertex is a colimit cocone if and only if the comparison from the
  colimit of presheaves becomes an isomorphism under sheafification.
* `DCAG.Sites.isLocallySurjective_iSupQuotientLift_iff`: the factorization through `O/⨆ I` is
  locally surjective if and only if the morphism is.
* `AlgebraicGeometry.Space.nonempty_isColimit_idealQuotientAlgCocone_iff`: the cocone
  `idealQuotientAlgCocone` is a colimit cocone if and only if the comparison from the objectwise
  quotient of `ℬ` by the supremum of the family becomes an isomorphism under sheafification.

## References

* [Stacks Project, Tag 082A](https://stacks.math.columbia.edu/tag/082A)
* [Stacks Project, Tag 086Z](https://stacks.math.columbia.edu/tag/086Z)
* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe v₁ u₁ v₂ u₂ w' w u

namespace DCAG.SheafifyColimit

/-! ### Sheafifying a presheaf cocone -/

variable {C : Type u₁} [Category.{v₁} C] {A : Type u₂} [Category.{v₂} A]
    {K : GrothendieckTopology C} [HasSheafify K A] {P : Type w} [Category.{w'} P]
    {Q : P ⥤ Cᵒᵖ ⥤ A} {T : Sheaf K A}

/-- The cocone of sheafifications obtained from a cocone of presheaves whose vertex is a sheaf. -/
def sheafifyCocone (κ : Q ⟶ (Functor.const P).obj T.obj) :
    Q ⋙ presheafToSheaf K A ⟶ (Functor.const P).obj T where
  app p := ⟨sheafifyLift K (κ.app p) T.property⟩
  naturality p q g := by
    have e : Q.map g ≫ κ.app q = κ.app p := (κ.naturality g).trans (Category.comp_id _)
    refine Sheaf.hom_ext ?_
    refine Eq.trans ?_ (Category.comp_id (sheafifyLift K (κ.app p) T.property)).symm
    change sheafifyMap K (Q.map g) ≫ sheafifyLift K (κ.app q) T.property =
      sheafifyLift K (κ.app p) T.property
    rw [sheafifyMap_sheafifyLift, e]

/-- The morphism `sheafify (colim Q) ⟶ T` given by a colimit cocone of presheaves and a morphism
from its vertex to `T`. -/
def comparisonHom (c : Cocone Q) (η : c.pt ⟶ T.obj) :
    (presheafToSheaf K A).obj c.pt ⟶ T :=
  (presheafToSheaf K A).map η ≫ (sheafificationIso T).inv

/-- `comparisonHom c η` is the sheafification of `η` followed by the inverse of the sheafification
isomorphism of `T`. -/
theorem comparisonHom_eq (c : Cocone Q) (η : c.pt ⟶ T.obj) :
    comparisonHom c η =
      (presheafToSheaf K A).map η ≫ (sheafificationIso T).inv :=
  rfl

/-- If `η` factors the presheaf cocone `κ` through `c`, then each leg of the sheafified cocone of
`c` followed by `comparisonHom c η` is the corresponding leg of `sheafifyCocone κ`. -/
theorem mapCocone_ι_comp_comparisonHom (κ : Q ⟶ (Functor.const P).obj T.obj) (c : Cocone Q)
    (η : c.pt ⟶ T.obj) (hη : ∀ p, c.ι.app p ≫ η = κ.app p) (p : P) :
    ((presheafToSheaf K A).mapCocone c).ι.app p ≫ comparisonHom c η =
      (sheafifyCocone κ).app p := by
  rw [comparisonHom_eq]
  have hι : ((presheafToSheaf K A).mapCocone c).ι.app p =
      (presheafToSheaf K A).map (c.ι.app p) := rfl
  rw [hι, ← Category.assoc, ← Functor.map_comp, hη, Iso.comp_inv_eq]
  refine Sheaf.hom_ext ?_
  change sheafifyMap K (κ.app p) =
    sheafifyLift K (κ.app p) T.property ≫ toSheafify K T.obj
  refine sheafify_hom_ext K _ _ ((presheafToSheaf K A).obj T.obj).property ?_
  exact (toSheafify_naturality K (κ.app p)).symm.trans
    (toSheafify_sheafifyLift_assoc K (κ.app p) T.property _).symm

/-- The sheafification of a cocone of presheaves with a sheaf as vertex is a colimit cocone if and
only if the comparison from the colimit of presheaves becomes an isomorphism under sheafification.
-/
theorem nonempty_isColimit_sheafifyCocone_iff (κ : Q ⟶ (Functor.const P).obj T.obj)
    (c : Cocone Q) (hc : IsColimit c) (η : c.pt ⟶ T.obj)
    (hη : ∀ p, c.ι.app p ≫ η = κ.app p) :
    Nonempty (IsColimit (Cocone.mk T (sheafifyCocone κ))) ↔ K.W η := by
  have hL : IsColimit ((presheafToSheaf K A).mapCocone c) :=
    isColimitOfPreserves (presheafToSheaf K A) hc
  have hdesc : hL.desc (Cocone.mk T (sheafifyCocone κ)) = comparisonHom c η :=
    (hL.uniq (Cocone.mk T (sheafifyCocone κ)) (comparisonHom c η)
      (mapCocone_ι_comp_comparisonHom κ c η hη)).symm
  rw [K.W_iff]
  constructor
  · rintro ⟨hd⟩
    have hiso : IsIso (hL.desc (Cocone.mk T (sheafifyCocone κ))) := by
      refine ⟨hd.desc ((presheafToSheaf K A).mapCocone c),
        hL.hom_ext fun p ↦ ?_, hd.hom_ext fun p ↦ ?_⟩
      · rw [← Category.assoc, hL.fac, hd.fac, Category.comp_id]
      · rw [← Category.assoc, hd.fac, hL.fac, Category.comp_id]
    rw [hdesc, comparisonHom_eq] at hiso
    exact IsIso.of_isIso_comp_right _ (sheafificationIso T).inv
  · intro h
    have hiso : IsIso (hL.desc (Cocone.mk T (sheafifyCocone κ))) := by
      rw [hdesc, comparisonHom_eq]
      infer_instance
    exact ⟨hL.ofPointIso⟩

end DCAG.SheafifyColimit

namespace DCAG.Sites

/-! ### The quotient by the supremum of a family of sheaves of ideals -/

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] {O : Sheaf J CommRingCat.{u}}
    {P : Type w} [Category.{w'} P]

/-- The supremum of the ideals of sections of a family of sheaves of ideals over an object of the
site. -/
def iSupSectionIdeal (ι : P → IdealSubsheaf O) (X : Cᵒᵖ) : Ideal (O.obj.obj X) :=
  ⨆ p, sectionIdeal (ι p) X

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The ideal of sections of each member of the family is contained in the ideal of sections of the
supremum. -/
theorem le_iSupSectionIdeal (ι : P → IdealSubsheaf O) (p : P) (X : Cᵒᵖ) :
    sectionIdeal (ι p) X ≤ iSupSectionIdeal ι X :=
  le_iSup (fun q ↦ sectionIdeal (ι q) X) p

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- Restriction along a morphism of the site maps sections of the supremum to sections of the
supremum. -/
theorem map_mem_iSupSectionIdeal (ι : P → IdealSubsheaf O) {X Y : Cᵒᵖ} (f : X ⟶ Y)
    {a : O.obj.obj X} (ha : a ∈ iSupSectionIdeal ι X) :
    O.obj.map f a ∈ iSupSectionIdeal ι Y := by
  have h : iSupSectionIdeal ι X ≤ Ideal.comap (O.obj.map f).hom (iSupSectionIdeal ι Y) :=
    iSup_le fun p _ hx ↦
      le_iSupSectionIdeal ι p Y (map_mem_sectionIdeal (ι p) f hx)
  exact h ha

/-- The objectwise quotient of a sheaf of commutative rings by the supremum of a family of sheaves
of ideals, a presheaf of commutative rings. -/
def iSupQuotientPresheaf (ι : P → IdealSubsheaf O) : Cᵒᵖ ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (O.obj.obj X ⧸ iSupSectionIdeal ι X)
  map {X Y} f := CommRingCat.ofHom
    (Ideal.quotientMap (iSupSectionIdeal ι Y) (O.obj.map f).hom
      fun _ h ↦ map_mem_iSupSectionIdeal ι f h)
  map_id X := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext a
    change Ideal.Quotient.mk (iSupSectionIdeal ι X) (O.obj.map (𝟙 X) a) =
      Ideal.Quotient.mk (iSupSectionIdeal ι X) a
    exact congrArg (Ideal.Quotient.mk _) (ConcreteCategory.congr_hom (O.obj.map_id X) a)
  map_comp {X Y Z} f g := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext a
    change Ideal.Quotient.mk (iSupSectionIdeal ι Z) (O.obj.map (f ≫ g) a) =
      Ideal.Quotient.mk (iSupSectionIdeal ι Z) (O.obj.map g (O.obj.map f a))
    exact congrArg (Ideal.Quotient.mk _) (ConcreteCategory.congr_hom (O.obj.map_comp f g) a)

/-- The comparison `O/I_p ⟶ O/⨆ I` of the quotient by one member of the family with the quotient by
the supremum. -/
def quotientPresheafToISup (ι : P → IdealSubsheaf O) (p : P) :
    quotientPresheaf (ι p) ⟶ iSupQuotientPresheaf ι where
  app X := CommRingCat.ofHom (Ideal.Quotient.factor (le_iSupSectionIdeal ι p X))
  naturality {X Y} f := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext a
    rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The comparison of objectwise quotients for `I ≤ I` is the identity. -/
theorem quotientPresheafMapOfLE_refl (I : IdealSubsheaf O) (h : I ≤ I) :
    quotientPresheafMapOfLE h = 𝟙 (quotientPresheaf I) := by
  ext X : 2
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext a
  rfl

/-- The diagram `p ↦ O/I_p` of objectwise quotients of a sheaf of commutative rings by a family of
sheaves of ideals growing along the index. -/
def quotientPresheafFunctor (ι : P → IdealSubsheaf O)
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) : P ⥤ Cᵒᵖ ⥤ CommRingCat.{u} where
  obj p := quotientPresheaf (ι p)
  map {p q} g := quotientPresheafMapOfLE (hι p q g)
  map_id p := quotientPresheafMapOfLE_refl (ι p) (hι p p (𝟙 p))
  map_comp {_ _ _} _ _ := (quotientPresheafMapOfLE_comp _ _).symm

/-- The cocone of the objectwise quotients over the quotient by the supremum. -/
def iSupQuotientCocone (ι : P → IdealSubsheaf O) (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) :
    quotientPresheafFunctor ι hι ⟶ (Functor.const P).obj (iSupQuotientPresheaf ι) where
  app p := quotientPresheafToISup ι p
  naturality p q g := by
    ext X : 2
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext a
    rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- For a filtered family of sheaves of ideals growing along the index, the ideals of sections over
a fixed object form a directed family. -/
theorem directed_sectionIdeal (ι : P → IdealSubsheaf O) [IsFiltered P]
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) (X : Cᵒᵖ) :
    Directed (· ≤ ·) fun p ↦ sectionIdeal (ι p) X := by
  intro p q
  have hle : ∀ {p q : P}, (p ⟶ q) → sectionIdeal (ι p) X ≤ sectionIdeal (ι q) X :=
    fun g _ ha ↦ SheafOfModules.Submodule.le_iff.1 (hι _ _ g) X ha
  exact ⟨IsFiltered.max p q, hle (IsFiltered.leftToMax p q), hle (IsFiltered.rightToMax p q)⟩

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- For a filtered family of sheaves of ideals growing along the index, a section lies in the
supremum if and only if it lies in some member of the family. -/
theorem mem_iSupSectionIdeal_iff (ι : P → IdealSubsheaf O) [IsFiltered P]
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) (X : Cᵒᵖ) (a : O.obj.obj X) :
    a ∈ iSupSectionIdeal ι X ↔ ∃ p, a ∈ sectionIdeal (ι p) X :=
  have : Nonempty P := IsFiltered.nonempty
  Submodule.mem_iSup_of_directed _ (directed_sectionIdeal ι hι X)

/-- For a filtered family of sheaves of ideals the objectwise quotient by the supremum is the
colimit of the objectwise quotients. -/
@[ega "IV 5.13.1" "Clause (i), special case"]
def isColimitISupQuotientCocone (ι : P → IdealSubsheaf O) [IsFiltered P]
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) :
    IsColimit (Cocone.mk (iSupQuotientPresheaf ι) (iSupQuotientCocone ι hι)) := by
  refine evaluationJointlyReflectsColimits _ fun X ↦ ?_
  refine DCAG.QuasiCompactColimit.isColimitOfJointlySurjective _ ?_ ?_
  · intro x
    obtain ⟨p⟩ := IsFiltered.nonempty (C := P)
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := iSupSectionIdeal ι X) x
    exact ⟨p, Ideal.Quotient.mk (sectionIdeal (ι p) X) a, rfl⟩
  · intro p x y hxy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := sectionIdeal (ι p) X) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := sectionIdeal (ι p) X) y
    have hab : a - b ∈ iSupSectionIdeal ι X := by
      have h : Ideal.Quotient.mk (iSupSectionIdeal ι X) a =
          Ideal.Quotient.mk (iSupSectionIdeal ι X) b := hxy
      exact (Submodule.Quotient.eq _).1 h
    obtain ⟨q, hq⟩ := (mem_iSupSectionIdeal_iff ι hι X _).1 hab
    refine ⟨IsFiltered.max p q, IsFiltered.leftToMax p q, ?_⟩
    have hle : sectionIdeal (ι q) X ≤ sectionIdeal (ι (IsFiltered.max p q)) X := fun _ ha ↦
      SheafOfModules.Submodule.le_iff.1 (hι q _ (IsFiltered.rightToMax p q)) X ha
    exact (Submodule.Quotient.eq _).2 (hle hq)

/-- The factorization, through the objectwise quotient by a sheaf of ideals, of a morphism of
presheaves of commutative rings which is zero on the ideal. -/
def quotientPresheafLift (I : IdealSubsheaf O) {R : Cᵒᵖ ⥤ CommRingCat.{u}} (g : O.obj ⟶ R)
    (hI : ∀ (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ I.obj X → (g.app X).hom a = 0) :
    quotientPresheaf I ⟶ R where
  app X := CommRingCat.ofHom
    (Ideal.Quotient.lift (sectionIdeal I X) (g.app X).hom fun a ha ↦ hI X a ha)
  naturality {X Y} f := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ConcreteCategory.congr_hom (g.naturality f) a

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- A morphism which is zero on every member of a family of sheaves of ideals is zero on the
supremum of their sections. -/
theorem apply_eq_zero_of_mem_iSupSectionIdeal (ι : P → IdealSubsheaf O)
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (g : O.obj ⟶ R)
    (hI : ∀ (p : P) (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ (ι p).obj X → (g.app X).hom a = 0)
    (X : Cᵒᵖ) (a : O.obj.obj X) (ha : a ∈ iSupSectionIdeal ι X) : (g.app X).hom a = 0 := by
  have h : iSupSectionIdeal ι X ≤ RingHom.ker (g.app X).hom :=
    iSup_le fun p _ hx ↦ RingHom.mem_ker.2 (hI p X _ hx)
  exact RingHom.mem_ker.1 (h ha)

/-- The factorization, through the objectwise quotient by the supremum, of a morphism of presheaves
of commutative rings which is zero on every member of a family of sheaves of ideals. -/
def iSupQuotientLift (ι : P → IdealSubsheaf O) {R : Cᵒᵖ ⥤ CommRingCat.{u}} (g : O.obj ⟶ R)
    (hI : ∀ (p : P) (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ (ι p).obj X → (g.app X).hom a = 0) :
    iSupQuotientPresheaf ι ⟶ R where
  app X := CommRingCat.ofHom
    (Ideal.Quotient.lift (iSupSectionIdeal ι X) (g.app X).hom
      (apply_eq_zero_of_mem_iSupSectionIdeal ι g hI X))
  naturality {X Y} f := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := iSupSectionIdeal ι X) x
    exact ConcreteCategory.congr_hom (g.naturality f) a

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- For `I ≤ I'`, the comparison `O/I ⟶ O/I'` followed by the factorization of `g` through `O/I'` is
the factorization of `g` through `O/I`. -/
theorem quotientPresheafMapOfLE_comp_quotientPresheafLift {I I' : IdealSubsheaf O} (h : I ≤ I')
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (g : O.obj ⟶ R)
    (hI : ∀ (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ I.obj X → (g.app X).hom a = 0)
    (hI' : ∀ (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ I'.obj X → (g.app X).hom a = 0) :
    quotientPresheafMapOfLE h ≫ quotientPresheafLift I' g hI' = quotientPresheafLift I g hI := by
  ext X : 2
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext a
  rfl

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The comparison `O/I_p ⟶ O/⨆ I` followed by the factorization of `g` through `O/⨆ I` is the
factorization of `g` through `O/I_p`. -/
theorem quotientPresheafToISup_comp_iSupQuotientLift (ι : P → IdealSubsheaf O)
    {R : Cᵒᵖ ⥤ CommRingCat.{u}} (g : O.obj ⟶ R)
    (hI : ∀ (p : P) (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ (ι p).obj X → (g.app X).hom a = 0)
    (p : P) :
    quotientPresheafToISup ι p ≫ iSupQuotientLift ι g hI =
      quotientPresheafLift (ι p) g (hI p) := by
  ext X : 2
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  ext a
  rfl

/-! ### The two local conditions on the comparison -/

variable {R : Cᵒᵖ ⥤ CommRingCat.{u}}

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The factorization of `g` through `O/⨆ I` sends the class of a section `a` to `g a`. -/
theorem iSupQuotientLift_app_mk (ι : P → IdealSubsheaf O) (g : O.obj ⟶ R)
    (hI : ∀ (p : P) (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ (ι p).obj X → (g.app X).hom a = 0)
    (X : Cᵒᵖ) (a : O.obj.obj X) :
    ((iSupQuotientLift ι g hI).app X).hom (Ideal.Quotient.mk (iSupSectionIdeal ι X) a) =
      (g.app X).hom a :=
  rfl

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- A section is locally in the image of the factorization through `O/⨆ I` on the same sieve as it
is locally in the image of the morphism. -/
theorem imageSieve_iSupQuotientLift (ι : P → IdealSubsheaf O) (g : O.obj ⟶ R)
    (hI : ∀ (p : P) (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ (ι p).obj X → (g.app X).hom a = 0)
    {X : C} (s : R.obj (op X)) :
    Presheaf.imageSieve (iSupQuotientLift ι g hI) s = Presheaf.imageSieve g s := by
  ext V i
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := iSupSectionIdeal ι (op V)) t
    exact ⟨a, (iSupQuotientLift_app_mk ι g hI (op V) a).symm.trans ht⟩
  · rintro ⟨a, ha⟩
    exact ⟨Ideal.Quotient.mk (iSupSectionIdeal ι (op V)) a,
      (iSupQuotientLift_app_mk ι g hI (op V) a).trans ha⟩

omit [Category.{w', w} P] [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The factorization through `O/⨆ I` is locally surjective if and only if the morphism is. -/
theorem isLocallySurjective_iSupQuotientLift_iff (ι : P → IdealSubsheaf O) (g : O.obj ⟶ R)
    (hI : ∀ (p : P) (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ (ι p).obj X → (g.app X).hom a = 0) :
    Presheaf.IsLocallySurjective J (iSupQuotientLift ι g hI) ↔
      Presheaf.IsLocallySurjective J g := by
  refine ⟨fun _ ↦ ⟨fun s ↦ ?_⟩, fun _ ↦ ⟨fun s ↦ ?_⟩⟩
  · rw [← imageSieve_iSupQuotientLift ι g hI s]
    exact Presheaf.imageSieve_mem J _ s
  · rw [imageSieve_iSupQuotientLift ι g hI s]
    exact Presheaf.imageSieve_mem J _ s

/-- The sieve of restrictions of a section of `O` lying in some member of a family of sheaves of
ideals. -/
def memSieve (ι : P → IdealSubsheaf O) {X : Cᵒᵖ} (a : O.obj.obj X) : Sieve X.unop where
  arrows V h := ∃ p, O.obj.map h.op a ∈ sectionIdeal (ι p) (op V)
  downward_closed := by
    rintro V W h ⟨p, hp⟩ k
    refine ⟨p, ?_⟩
    have : O.obj.map (k ≫ h).op a = O.obj.map k.op (O.obj.map h.op a) :=
      ConcreteCategory.congr_hom (O.obj.map_comp h.op k.op) a
    rw [this]
    exact map_mem_sectionIdeal (ι p) k.op hp

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The equalizer sieve of two classes in the quotient by the supremum is the sieve of restrictions
of the difference of representatives lying in some member of the family. -/
theorem equalizerSieve_mk_eq_memSieve (ι : P → IdealSubsheaf O) [IsFiltered P]
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) {X : Cᵒᵖ} (a b : O.obj.obj X) :
    Presheaf.equalizerSieve (F := iSupQuotientPresheaf ι)
        (Ideal.Quotient.mk (iSupSectionIdeal ι X) a)
        (Ideal.Quotient.mk (iSupSectionIdeal ι X) b) =
      memSieve ι (a - b) := by
  ext V h
  have hmap : ∀ c : O.obj.obj X, (iSupQuotientPresheaf ι).map h.op
      (Ideal.Quotient.mk (iSupSectionIdeal ι X) c) =
      Ideal.Quotient.mk (iSupSectionIdeal ι (op V)) (O.obj.map h.op c) := fun _ ↦ rfl
  change (iSupQuotientPresheaf ι).map h.op (Ideal.Quotient.mk (iSupSectionIdeal ι X) a) =
      (iSupQuotientPresheaf ι).map h.op (Ideal.Quotient.mk (iSupSectionIdeal ι X) b) ↔
    ∃ p, O.obj.map h.op (a - b) ∈ sectionIdeal (ι p) (op V)
  rw [hmap, hmap, map_sub]
  exact ⟨fun hab ↦ (mem_iSupSectionIdeal_iff ι hι _ _).1 ((Submodule.Quotient.eq _).1 hab),
    fun hab ↦ (Submodule.Quotient.eq _).2 ((mem_iSupSectionIdeal_iff ι hι _ _).2 hab)⟩

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The factorization of `g` through `O/⨆ I` is locally injective if and only if every section of
`O` in the kernel of `g` lies locally in some member of the family. -/
theorem isLocallyInjective_iSupQuotientLift_iff (ι : P → IdealSubsheaf O) [IsFiltered P]
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) (g : O.obj ⟶ R)
    (hI : ∀ (p : P) (X : Cᵒᵖ) (a : O.obj.obj X), a ∈ (ι p).obj X → (g.app X).hom a = 0) :
    Presheaf.IsLocallyInjective J (iSupQuotientLift ι g hI) ↔
      ∀ (X : Cᵒᵖ) (a : O.obj.obj X), (g.app X).hom a = 0 → memSieve ι a ∈ J X.unop := by
  constructor
  · intro h X a ha
    have hz : ((iSupQuotientLift ι g hI).app X).hom
          (Ideal.Quotient.mk (iSupSectionIdeal ι X) a) =
        ((iSupQuotientLift ι g hI).app X).hom
          (Ideal.Quotient.mk (iSupSectionIdeal ι X) 0) := by
      rw [iSupQuotientLift_app_mk, iSupQuotientLift_app_mk, ha, map_zero]
    have := Presheaf.equalizerSieve_mem J (iSupQuotientLift ι g hI) _ _ hz
    rwa [equalizerSieve_mk_eq_memSieve ι hι, sub_zero] at this
  · intro h
    refine ⟨fun {X} x y hxy ↦ ?_⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := iSupSectionIdeal ι X) x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective (I := iSupSectionIdeal ι X) y
    rw [equalizerSieve_mk_eq_memSieve ι hι]
    refine h X (a - b) ?_
    rw [map_sub, ← iSupQuotientLift_app_mk ι g hI X a, ← iSupQuotientLift_app_mk ι g hI X b, hxy,
      sub_self]

end DCAG.Sites

namespace AlgebraicGeometry.Space

/-! ### The colimit of the system of quotients of an algebra sheaf on an algebraic space -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {Y : AlgebraicSpaces B S hS}

/-- The diagram `p ↦ ℬ(·)/ℐ_p(·)` of objectwise quotients underlying the diagram
`idealQuotientDiagram` of quotients of `ℬ` by the family. -/
abbrev idealQuotientPresheafDiagram (ℬ : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) {P : Type u}
    [SmallCategory P] (ι : P → ℬ.IdealSheaf) (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) :
    P ⥤ (SmallEtale B S hS Y.1)ᵒᵖ ⥤ CommRingCat.{u} :=
  DCAG.Sites.quotientPresheafFunctor (O := ℬ.right) ι hι

/-- The cocone of the objectwise quotients over the underlying presheaf of the target. -/
def idealQuotientPresheafCocone (ℬ : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) {P : Type u}
    [SmallCategory P] (ι : P → ℬ.IdealSheaf) (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q)
    (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) (f : ℬ ⟶ A)
    (hkill : ∀ (p : P) (U : (SmallEtale B S hS Y.1)ᵒᵖ) (a : ℬ.right.obj.obj U),
      a ∈ (ι p).obj U → (f.right.hom.app U).hom a = 0) :
    idealQuotientPresheafDiagram ℬ ι hι ⟶ (Functor.const P).obj A.right.obj where
  app p := DCAG.Sites.quotientPresheafLift (O := ℬ.right) (ι p) f.right.hom (hkill p)
  naturality p q g :=
    (DCAG.Sites.quotientPresheafMapOfLE_comp_quotientPresheafLift (O := ℬ.right)
      (hι p q g) f.right.hom (hkill p) (hkill q)).trans (Category.comp_id _).symm

/-- The cocone of algebra sheaves over the system of quotients `ℬ/ℐ_p` given by a morphism from `ℬ`
which is zero on every `ℐ_p`. -/
def idealQuotientAlgCocone (ℬ : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) {P : Type u}
    [SmallCategory P] (ι : P → ℬ.IdealSheaf) (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q)
    (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) (f : ℬ ⟶ A)
    (hkill : ∀ (p : P) (U : (SmallEtale B S hS Y.1)ᵒᵖ) (a : ℬ.right.obj.obj U),
      a ∈ (ι p).obj U → (f.right.hom.app U).hom a = 0) :
    idealQuotientDiagram ℬ ι hι ⟶ (Functor.const P).obj A where
  app p := AlgebraSheaf.idealQuotientLift f (ι p) (hkill p)
  naturality p q g :=
    (AlgebraSheaf.idealQuotientMapOfLE_comp_idealQuotientLift f (hι p q g)
      (hkill p) (hkill q)).trans (Category.comp_id _).symm

/-- Forgetting the algebra structure takes the cocone of quotients to the sheafification of the
cocone of objectwise quotients. -/
theorem forget_mapCocone_idealQuotientAlgCocone (ℬ : AlgebraSheaf.{u, u} B S hS Y.1 Y.2)
    {P : Type u} [SmallCategory P] (ι : P → ℬ.IdealSheaf)
    (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q) (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) (f : ℬ ⟶ A)
    (hkill : ∀ (p : P) (U : (SmallEtale B S hS Y.1)ᵒᵖ) (a : ℬ.right.obj.obj U),
      a ∈ (ι p).obj U → (f.right.hom.app U).hom a = 0) :
    AlgebraSheaf.forget.mapCocone (Cocone.mk A (idealQuotientAlgCocone ℬ ι hι A f hkill)) =
      Cocone.mk A.right
        (DCAG.SheafifyColimit.sheafifyCocone (idealQuotientPresheafCocone ℬ ι hι A f hkill)) :=
  rfl

/-- The cocone `idealQuotientAlgCocone` is a colimit cocone if and only if the comparison from the
objectwise quotient of `ℬ` by the supremum of the family becomes an isomorphism under
sheafification. -/
theorem nonempty_isColimit_idealQuotientAlgCocone_iff
    (ℬ : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) {P : Type u} [SmallCategory P] [IsFiltered P]
    (ι : P → ℬ.IdealSheaf) (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q)
    (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) (f : ℬ ⟶ A)
    (hkill : ∀ (p : P) (U : (SmallEtale B S hS Y.1)ᵒᵖ) (a : ℬ.right.obj.obj U),
      a ∈ (ι p).obj U → (f.right.hom.app U).hom a = 0) :
    Nonempty (IsColimit (Cocone.mk A (idealQuotientAlgCocone ℬ ι hι A f hkill))) ↔
      (SmallEtale.topology B S hS Y.1).W
        (DCAG.Sites.iSupQuotientLift (O := ℬ.right) ι f.right.hom hkill) := by
  have : IsConnected P := IsFiltered.isConnected P
  rw [AlgebraSheaf.nonempty_isColimit_forget_iff,
    forget_mapCocone_idealQuotientAlgCocone ℬ ι hι A f hkill]
  have hfac : ∀ p : P, DCAG.Sites.quotientPresheafToISup (O := ℬ.right) ι p ≫
        DCAG.Sites.iSupQuotientLift (O := ℬ.right) ι f.right.hom hkill =
      (idealQuotientPresheafCocone ℬ ι hι A f hkill).app p := fun p ↦
    DCAG.Sites.quotientPresheafToISup_comp_iSupQuotientLift (O := ℬ.right) ι f.right.hom
      hkill p
  exact DCAG.SheafifyColimit.nonempty_isColimit_sheafifyCocone_iff
    (idealQuotientPresheafCocone ℬ ι hι A f hkill) _
    (DCAG.Sites.isColimitISupQuotientCocone (O := ℬ.right) ι hι) _ hfac

/-- The cocone `idealQuotientAlgCocone` is a colimit cocone if and only if `f` is locally surjective
and every section of `ℬ` in the kernel of `f` lies locally in one member of the family. -/
theorem nonempty_isColimit_idealQuotientAlgCocone_iff_locally
    (ℬ : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) {P : Type u} [SmallCategory P] [IsFiltered P]
    (ι : P → ℬ.IdealSheaf) (hι : ∀ p q : P, (p ⟶ q) → ι p ≤ ι q)
    (A : AlgebraSheaf.{u, u} B S hS Y.1 Y.2) (f : ℬ ⟶ A)
    (hkill : ∀ (p : P) (U : (SmallEtale B S hS Y.1)ᵒᵖ) (a : ℬ.right.obj.obj U),
      a ∈ (ι p).obj U → (f.right.hom.app U).hom a = 0) :
    Nonempty (IsColimit (Cocone.mk A (idealQuotientAlgCocone ℬ ι hι A f hkill))) ↔
      (Presheaf.IsLocallySurjective (SmallEtale.topology B S hS Y.1) f.right.hom ∧
        ∀ (U : (SmallEtale B S hS Y.1)ᵒᵖ) (a : ℬ.right.obj.obj U),
          (f.right.hom.app U).hom a = 0 →
            DCAG.Sites.memSieve (O := ℬ.right) ι a ∈ SmallEtale.topology B S hS Y.1 U.unop) := by
  rw [nonempty_isColimit_idealQuotientAlgCocone_iff ℬ ι hι A f hkill,
    GrothendieckTopology.W_iff_isLocallyBijective,
    DCAG.Sites.isLocallyInjective_iSupQuotientLift_iff (O := ℬ.right) ι hι f.right.hom hkill,
    DCAG.Sites.isLocallySurjective_iSupQuotientLift_iff (O := ℬ.right) ι f.right.hom hkill]
  exact and_comm

end AlgebraicGeometry.Space

end
