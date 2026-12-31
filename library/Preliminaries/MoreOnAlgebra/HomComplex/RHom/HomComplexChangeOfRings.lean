/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexChangeOfRings.lean
StacksFrontier/Homology/HomComplex/RHom/BaseChange/HomComplexAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.HomToInjectiveSingle
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveHomotopy
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedComposition
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.RestrictScalarsLaxTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction

/-!
# Change of rings for the Hom complex

For a homomorphism `f : R →+* A` of commutative rings and a map `q : J|_R ⟶ I` of complexes of
`R`-modules: the map `Hom_A(A ⊗ K, J)|_R ⟶ Hom_R(K, I)`.

## Main definitions

* `DCAG.DerivedHom.BaseChange.homComplexChangeOfRingsMap`: the map.

## Main results

* `DCAG.DerivedHom.BaseChange.isIso_homComplexChangeOfRingsMap`: it is an isomorphism if `q` is.
* `DCAG.DerivedHom.BaseChange.quasiIso_homComplexChangeOfRingsMap_of_kFlat`: it is a
  quasi-isomorphism for `K` K-flat, `J`, `I` K-injective and `q` a quasi-isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex HomComplex HomologicalComplex DCAG.HomComplex.TensorHomMap

universe uR uA uM wR wA

namespace CochainComplex.DerivedExtensionScalars

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
  [HasDerivedCategory.{wA} (ModuleCat.{max uR uA uM} A)]
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤ DerivedCategory (ModuleCat.{max uR uA uM} A))
  (α : DerivedCategory.Q ⋙ F ⟶
    (ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex (.up ℤ) ⋙
      DerivedCategory.Q)
  [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{max uR uA uM} R) (.up ℤ))]

/-- The transpose of `F(X) ⟶ A ⊗ X ⟶ W` under the derived adjunction is the transpose
`X ⟶ W|_R` of the map of complexes. -/
theorem derivedExtensionScalarsAdjunction_homEquiv_Q_map
    (X : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (W : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (g : ((ModuleCat.extendScalars.{uR, uA, max uR uA uM} f).mapHomologicalComplex (.up ℤ)).obj X ⟶
      W) :
    (derivedExtensionScalarsAdjunction.{uR, uA, uM} f F α).homEquiv
        (DerivedCategory.Q.obj X) (DerivedCategory.Q.obj W) (α.app X ≫ DerivedCategory.Q.map g) =
      DerivedCategory.Q.map
          (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
            (.up ℤ)).homEquiv X W g) ≫
        (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
          W := by
  have h := (ModuleCat.restrictScalars.{max uR uA uM, uR, uA}
    f).mapDerivedCategoryFactors.inv.naturality g
  dsimp only [Functor.comp_map] at h
  rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
    derivedExtensionScalarsAdjunction_unit_app.{uR, uA, uM} f F α X, Category.assoc,
    Adjunction.homEquiv_unit, Functor.map_comp, Category.assoc, h]

end CochainComplex.DerivedExtensionScalars

namespace DCAG.DerivedHom.BaseChange

section Map

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)

/-- The map `Hom_A(A ⊗ K, J)|_R ⟶ Hom_R(K, I)` of Hom complexes given by a map `q : J|_R ⟶ I`:
the adjunction of extension and restriction of scalars in each degree, followed by `q`. -/
@[no_expose]
def homComplexChangeOfRingsMap (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (I : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (q : (restrictScalarsLarge.{uM, uR, uA} f).obj J ⟶ I) :
    (restrictScalarsLarge.{uM, uR, uA} f).obj
        (HomComplexR A ((extendScalarsLarge.{uM, uR, uA} f).obj K) J) ⟶ HomComplexR R K I :=
  let η := ((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
    (.up ℤ)).unit.app K
  let q' : ((ModuleCat.restrictScalars f).mapHomologicalComplex (.up ℤ)).obj J ⟶ I := q
  { f n := ModuleCat.ofHom
      (X := (ModuleCat.restrictScalars f).obj (.of A (Cochain _ J n)))
      { toFun z := (Cochain.ofHom η).comp ((z.map (ModuleCat.restrictScalars f)).comp
          (Cochain.ofHom q') (add_zero n)) (zero_add n)
        map_add' (z w : Cochain _ J n) := by
          refine Eq.trans ?_ (Cochain.comp_add (Cochain.ofHom η) _ _ (zero_add n))
          exact congrArg ((Cochain.ofHom η).comp · (zero_add n)) <|
            (congrArg (Cochain.comp · (Cochain.ofHom q') (add_zero n))
              (Cochain.map_add z w _)).trans (Cochain.add_comp _ _ _ _)
        map_smul' r (z : Cochain _ J n) := by
          refine Eq.trans ?_ (Cochain.comp_smul (Cochain.ofHom η) r _ (zero_add n))
          exact congrArg ((Cochain.ofHom η).comp · (zero_add n))
            (Cochain.smul_comp r (z.map (ModuleCat.restrictScalars f)) _ _) }
    comm' n m _ := ModuleCat.hom_ext <| LinearMap.ext fun (z : Cochain _ J n) ↦
      (δ_ofHom_comp η _ m).trans <| congrArg ((Cochain.ofHom η).comp · (zero_add m)) <|
        (δ_comp_ofHom _ q' m).trans <|
          congrArg (Cochain.comp · (Cochain.ofHom q') (add_zero m)) (δ_map _ _ z _) }

/-- The change-of-rings map in each degree. -/
theorem homComplexChangeOfRingsMap_f_apply (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (I : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (q : (restrictScalarsLarge.{uM, uR, uA} f).obj J ⟶ I)
    (n : ℤ) (z : Cochain ((extendScalarsLarge.{uM, uR, uA} f).obj K) J n)
    (p r : ℤ) (hpr : p + n = r) :
    (((homComplexChangeOfRingsMap.{uR, uA, uM} f K J I q).f n) z).v p r hpr =
      (ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).homEquiv
        (K.X p) (J.X r) (z.v p r hpr) ≫ q.f r := by
  refine (Cochain.zero_cochain_comp_v (Cochain.ofHom _) (Cochain.comp (z.map _)
    (Cochain.ofHom q) (add_zero n)) p r hpr).trans ?_
  rw [Cochain.comp_zero_cochain_v]
  refine Eq.trans ?_ (congrArg (· ≫ q.f r) ((ModuleCat.extendRestrictScalarsAdj f).homEquiv_unit
    (K.X p) (J.X r) (z.v p r hpr)).symm)
  exact Eq.trans (congr($(Cochain.ofHom_v _ p) ≫ _ ≫ $(Cochain.ofHom_v q r)))
    (Category.assoc _ _ _).symm

/-- The change-of-rings map is natural in the two complexes and in the map `J|_R ⟶ I`. -/
theorem homComplexChangeOfRingsMap_naturality
    {K K' : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ}
    {J J' : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ}
    {I I' : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ}
    (q : (restrictScalarsLarge.{uM, uR, uA} f).obj J ⟶ I)
    (q' : (restrictScalarsLarge.{uM, uR, uA} f).obj J' ⟶ I') (a : K' ⟶ K) (b : J ⟶ J') (c : I ⟶ I')
    (h : (restrictScalarsLarge.{uM, uR, uA} f).map b ≫ q' = q ≫ c) :
    (restrictScalarsLarge.{uM, uR, uA} f).map
          (map _ _ _ _ ((extendScalarsLarge.{uM, uR, uA} f).map a) b) ≫
        homComplexChangeOfRingsMap.{uR, uA, uM} f K' J' I' q' =
      homComplexChangeOfRingsMap.{uR, uA, uM} f K J I q ≫ map _ _ _ _ a c := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext <| LinearMap.ext fun z ↦
    Cochain.ext _ _ fun p r hpr ↦ ?_
  let w : Cochain ((extendScalarsLarge.{uM, uR, uA} f).obj K) J n := z
  refine (homComplexChangeOfRingsMap_f_apply f K' J' I' q' n (mapDeg _ _ _ _
    ((extendScalarsLarge.{uM, uR, uA} f).map a) b n w) p r hpr).trans ?_
  refine Eq.trans ?_ (mapDeg_v _ _ _ _ a c n
    ((homComplexChangeOfRingsMap f K J I q).f n w) p r hpr).symm
  rw [mapDeg_v, homComplexChangeOfRingsMap_f_apply]
  have hr : (ModuleCat.restrictScalars f).map (b.f r) ≫ q'.f r = q.f r ≫ c.f r :=
    HomologicalComplex.congr_hom h r
  refine congr($(((ModuleCat.extendRestrictScalarsAdj f).homEquiv_naturality_left (a.f p)
    (w.v p r hpr ≫ b.f r)).trans congr(a.f p ≫
      $((ModuleCat.extendRestrictScalarsAdj f).homEquiv_naturality_right (w.v p r hpr) (b.f r))))
        ≫ q'.f r).trans ?_
  exact (Category.assoc _ _ _).trans <| congrArg (a.f p ≫ ·) <| (Category.assoc _ _ _).trans <|
    (congrArg (_ ≫ ·) hr).trans (Category.assoc _ _ _).symm

/-- For an isomorphism `q` the change-of-rings map is an isomorphism. -/
@[sga "4 XVII 1.1.12" "special case"]
instance isIso_homComplexChangeOfRingsMap (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (I : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (q : (restrictScalarsLarge.{uM, uR, uA} f).obj J ⟶ I) [IsIso q] :
    IsIso (homComplexChangeOfRingsMap.{uR, uA, uM} f K J I q) := by
  let e (p r : ℤ) := ((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).homEquiv
    (K.X p) (J.X r)).trans (Iso.homToEquiv ((HomologicalComplex.eval _ _ r).mapIso (asIso q)))
  suffices ∀ n, IsIso ((homComplexChangeOfRingsMap.{uR, uA, uM} f K J I q).f n) from
    HomologicalComplex.Hom.isIso_of_components _
  refine fun n ↦ (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun z w h ↦ ?_, fun z ↦ ?_⟩
  · exact Cochain.ext _ _ fun p r hpr ↦ (e p r).injective <|
      (homComplexChangeOfRingsMap_f_apply f K J I q n z p r hpr).symm.trans <|
        congr(Cochain.v $h p r hpr).trans (homComplexChangeOfRingsMap_f_apply f K J I q n w p r hpr)
  · exact ⟨Cochain.mk fun p r hpr ↦ (e p r).symm (Cochain.v z p r hpr), Cochain.ext _ _
      fun p r hpr ↦ (homComplexChangeOfRingsMap_f_apply f K J I q n _ p r hpr).trans
        ((e p r).apply_symm_apply _)⟩

/-- The change-of-rings map is the one of the identity of `J|_R`, followed by `q`. -/
theorem homComplexChangeOfRingsMap_eq_comp_postcomp
    (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (I : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (q : (restrictScalarsLarge.{uM, uR, uA} f).obj J ⟶ I) :
    homComplexChangeOfRingsMap.{uR, uA, uM} f K J I q =
      homComplexChangeOfRingsMap.{uR, uA, uM} f K J _ (𝟙 _) ≫ postcomp R K _ I q := by
  have h := homComplexChangeOfRingsMap_naturality f (𝟙 _) q (𝟙 K) (𝟙 J) q
    (by rw [CategoryTheory.Functor.map_id])
  rwa [CategoryTheory.Functor.map_id, map_id_left, map_id_left, postcomp_id,
    CategoryTheory.Functor.map_id, Category.id_comp] at h

end Map

section QuasiIso

variable {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
  [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
  [HasDerivedCategory.{wA} (ModuleCat.{max uR uA uM} A)]
  (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤ DerivedCategory (ModuleCat.{max uR uA uM} A))
  (α : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge.{uM, uR, uA} f ⋙ DerivedCategory.Q)
  [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{max uR uA uM} R) (.up ℤ))]

private lemma exists_adjunction_homEquiv_Q_map :
    ∃ a : F ⊣ (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategory,
      ∀ (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
        (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
        (g : (extendScalarsLarge.{uM, uR, uA} f).obj K ⟶ J),
        a.homEquiv _ _ (α.app K ≫ DerivedCategory.Q.map g) =
          DerivedCategory.Q.map (((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA}
            f).mapHomologicalComplex (.up ℤ)).homEquiv K J g) ≫
            (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors.inv.app
              J :=
  let α' : DerivedCategory.Q ⋙ F ⟶ (ModuleCat.extendScalars.{uR, uA, max uR uA uM}
    f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q := α
  have : F.IsLeftDerivedFunctor α' (quasiIso _ (.up ℤ)) := ‹_›
  ⟨_, DerivedExtensionScalars.derivedExtensionScalarsAdjunction_homEquiv_Q_map.{uR, uA, uM} f F α'⟩

include α

/-- Every map in the derived category from a K-flat complex to the restriction of scalars of a
K-injective complex is a map of complexes. -/
theorem Q_map_surjective_restrictScalars_of_kFlat
    {K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ} (hK : K.KFlat)
    (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ) [J.IsKInjective] :
    Function.Surjective (DerivedCategory.Q.map :
      (K ⟶ (restrictScalarsLarge.{uM, uR, uA} f).obj J) → _) := by
  intro d
  have := DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{uR, uA, uM} f F α K hK
  obtain ⟨a, ha⟩ := exists_adjunction_homEquiv_Q_map f F α
  let β := (ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapDerivedCategoryFactors
  obtain ⟨g, hg⟩ := DerivedCategory.Q_map_surjective_of_isKInjective _ J
    (inv (α.app K) ≫ (a.homEquiv _ _).symm (d ≫ β.inv.app J))
  refine ⟨((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
    (.up ℤ)).homEquiv K J g, (cancel_mono (β.inv.app J)).1 ?_⟩
  refine (ha K J g).symm.trans ?_
  rw [hg, IsIso.hom_inv_id_assoc]
  exact Equiv.apply_symm_apply _ _

/-- Two maps from a K-flat complex to the restriction of scalars of a K-injective complex are
homotopic if they agree in the derived category. -/
theorem quotient_map_eq_restrictScalars_of_Q_map_eq
    {K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ} (hK : K.KFlat)
    {J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ} [J.IsKInjective]
    {b c : K ⟶ (restrictScalarsLarge.{uM, uR, uA} f).obj J}
    (h : DerivedCategory.Q.map b = DerivedCategory.Q.map c) :
    (HomotopyCategory.quotient _ (.up ℤ)).map b = (HomotopyCategory.quotient _ (.up ℤ)).map c := by
  have := DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{uR, uA, uM} f F α K hK
  obtain ⟨a, ha⟩ := exists_adjunction_homEquiv_Q_map f F α
  let e := ((ModuleCat.extendRestrictScalarsAdj.{max uR uM, uR, uA} f).mapHomologicalComplex
    (.up ℤ)).homEquiv K J
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  have h' := (cancel_epi (α.app K)).1 <| (a.homEquiv _ _).injective <|
    (ha K J b).trans <| (congrArg (· ≫ _) h).trans (ha K J c).symm
  refine HomotopyCategory.eq_of_homotopy _ _ ?_
  exact (((ModuleCat.restrictScalars f).mapHomotopy (homotopyOfQMapEq h')).compLeft _)

end QuasiIso

/-- If maps from `K` to `M` are the same up to homotopy and in the derived category, then a
quasi-isomorphism from `M` to a K-injective complex is bijective on homotopy classes of maps from
`K`. -/
private lemma bijective_comp_quotient_map {C : Type*} [Category* C] [Abelian C]
    [HasDerivedCategory C] {K M I : CochainComplex C ℤ} [I.IsKInjective] (q : M ⟶ I) [QuasiIso q]
    (hs : Function.Surjective (DerivedCategory.Q.map : (K ⟶ M) → _))
    (hi : ∀ b c : K ⟶ M, DerivedCategory.Q.map b = DerivedCategory.Q.map c →
      (HomotopyCategory.quotient C (.up ℤ)).map b = (HomotopyCategory.quotient C (.up ℤ)).map c) :
    Function.Bijective fun h : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
      (HomotopyCategory.quotient C (.up ℤ)).obj M ↦
        h ≫ (HomotopyCategory.quotient C (.up ℤ)).map q := by
  refine ⟨fun b c h ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨b, rfl⟩ := (HomotopyCategory.quotient C _).map_surjective b
    obtain ⟨c, rfl⟩ := (HomotopyCategory.quotient C _).map_surjective c
    refine hi b c ((cancel_mono (DerivedCategory.Q.map q)).1 ?_)
    rw [← Functor.map_comp, ← Functor.map_comp]
    simp only [← Functor.map_comp] at h
    exact DerivedCategory.Q_map_eq_of_homotopy C (HomotopyCategory.homotopyOfEq _ _ h)
  · obtain ⟨b, rfl⟩ := (HomotopyCategory.quotient C _).map_surjective b
    obtain ⟨c, hc⟩ := hs (DerivedCategory.Q.map b ≫ inv (DerivedCategory.Q.map q))
    refine ⟨(HomotopyCategory.quotient C _).map c, ?_⟩
    dsimp only
    rw [← Functor.map_comp]
    exact quotient_map_eq_of_Q_map_eq (by rw [Functor.map_comp, hc, Category.assoc,
      IsIso.inv_hom_id, Category.comp_id])

/-- The change-of-rings map is a quasi-isomorphism for `K` K-flat, `J` and `I` K-injective and
`q : J|_R ⟶ I` a quasi-isomorphism. -/
theorem quasiIso_homComplexChangeOfRingsMap_of_kFlat
    {R : Type uR} {A : Type uA} [CommRing R] [CommRing A] (f : R →+* A)
    [HasDerivedCategory.{wR} (ModuleCat.{max uR uA uM} R)]
    [HasDerivedCategory.{wA} (ModuleCat.{max uR uA uM} A)]
    (K : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (J : CochainComplex (ModuleCat.{max uR uA uM} A) ℤ)
    (I : CochainComplex (ModuleCat.{max uR uA uM} R) ℤ)
    (q : (restrictScalarsLarge.{uM, uR, uA} f).obj J ⟶ I)
    (F : DerivedCategory (ModuleCat.{max uR uA uM} R) ⥤
      DerivedCategory (ModuleCat.{max uR uA uM} A))
    (α : DerivedCategory.Q ⋙ F ⟶ extendScalarsLarge.{uM, uR, uA} f ⋙ DerivedCategory.Q)
    [F.IsLeftDerivedFunctor α (quasiIso (ModuleCat.{max uR uA uM} R) (.up ℤ))]
    [J.IsKInjective] [I.IsKInjective] [QuasiIso q] (hK : K.KFlat) :
    QuasiIso (homComplexChangeOfRingsMap.{uR, uA, uM} f K J I q) := by
  suffices QuasiIso (postcomp R K _ I q) by
    rw [homComplexChangeOfRingsMap_eq_comp_postcomp]
    infer_instance
  refine (HomologicalComplex.quasiIso_map_iff_of_preservesHomology _
    (forget₂ (ModuleCat.{max uR uA uM} R) Ab)).1 <|
      (quasiIso_homComplex_iff q _ fun n z ↦ rfl).2 fun n ↦ ?_
  let e : (restrictScalarsLarge.{uM, uR, uA} f).obj (J⟦n⟧) ≅
      ((restrictScalarsLarge.{uM, uR, uA} f).obj J)⟦n⟧ :=
    ((ModuleCat.restrictScalars.{max uR uA uM, uR, uA} f).mapCochainComplexShiftIso n).app J
  have h := bijective_comp_quotient_map (e.hom ≫ q⟦n⟧')
    (Q_map_surjective_restrictScalars_of_kFlat f F α hK (J⟦n⟧))
    fun _ _ h ↦ quotient_map_eq_restrictScalars_of_Q_map_eq f F α hK (J := J⟦n⟧) h
  refine (iff_of_eq (congrArg _ (funext fun b ↦ ?_))).1 <|
    h.comp ((HomotopyCategory.quotient _ _).mapIso e.symm).homToEquiv.bijective
  simp [← Functor.map_comp]

end DCAG.DerivedHom.BaseChange
