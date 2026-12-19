module

public import BCHM.Session4.OrbitGeneric

/-! Constructing a proper invariant boundary without assuming a bound on
the sizes of the orbits of the correspondence. -/

@[expose] public noncomputable section
open scoped Classical
universe u
namespace BCHM.BPF.Orbit.Graph.Tuple
variable {A B K : Type u} [CommRing A] [CommRing B] [Field K]
    {G : Graph A B} {I : Ideal A} {x : A →+* K}
    (T : Tuple G x)

def ImageOf (D : Ideal T.C) : Ideal A := ⨅ i, D.comap (T.v i)

theorem memImage {L : Type u} [Field L] [IsAlgClosed L] (D : Ideal T.C) (y : A →+* L) :
    T.ImageOf D ≤ RingHom.ker y ↔
      ∃ (r : T.C →+* L) (i : T.ι), r.comp (T.v i) = y ∧ D ≤ RingHom.ker r := by
  rw [ImageOf,unionClosed]
  constructor
  · rintro ⟨i,hi⟩
    obtain ⟨r,hr,hr'⟩ := liftClosed _ (T.integral i) y D hi
    exact ⟨r,i,hr,hr'⟩
  · rintro ⟨r,i,rfl,hr⟩
    exact ⟨i,Ideal.comap_mono hr⟩

variable [IsAlgClosed K]

/-- Keep the other components, and the images of the exceptional
locus of the tuple. Every remaining point has at least one lift
and every such lift lists its entire orbit without repetitions. -/
theorem firstBoundary [IsNoetherianRing A]
    (hg : ∀ y, G.Path x y → RingHom.ker y ∈ I.minimalPrimes) :
    ∃ W : Ideal A, (∀ y, G.Path x y → ¬ W ≤ RingHom.ker y) ∧
      (∀ {L : Type u} [Field L] [IsAlgClosed L] (y : A →+* L),
        I ≤ RingHom.ker y → ¬ W ≤ RingHom.ker y →
        ∃ (r : T.C →+* L) (i : T.ι), r.comp (T.v i) = y) ∧
      ∀ {L : Type u} [Field L] [IsAlgClosed L] (r : T.C →+* L) (i : T.ι),
        ¬ W ≤ RingHom.ker (r.comp (T.v i)) → T.Complete r := by
  let S := {P : Ideal A | P ∈ I.minimalPrimes ∧ ∀ i, P ≠ RingHom.ker (T.v i)}
  have : Finite S := ((Ideal.finite_minimalPrimes_of_isNoetherianRing A I).subset
    (show S ⊆ I.minimalPrimes from fun _ h => h.1)).to_subtype
  obtain ⟨c,hc,ho⟩ := T.completeOpen
  let D := Ideal.span ({c} : Set T.C)
  let V : Ideal A := ⨅ P : S, P.val
  refine ⟨V ⊓ T.ImageOf D,?_,?_,?_⟩
  · intro y hy h
    obtain ⟨l,rfl⟩ := (T.orbit y).mp hy
    rcases (RingHom.ker_isPrime _).inf_le.mp h with h|h
    · obtain ⟨P,hP⟩ := (unionClosed (fun P : S => P.val) _).mp h
      have he := le_antisymm hP ((hg _ hy).2 P.property.1.1 hP)
      rw [kernelInj _ T.j T.inj] at he
      exact P.property.2 l he
    · obtain ⟨r,i,he,hr⟩ := (T.memImage D _).mp h
      have hinj := T.injectiveAt hg r i l he
      exact hc (hinj ((RingHom.mem_ker.mp ((Ideal.span_singleton_le_iff_mem _).mp hr)).trans
        (map_zero r).symm))
  · intro L _ _ y hI hW
    have : (RingHom.ker y).IsPrime := RingHom.ker_isPrime y
    obtain ⟨P,hP,hP'⟩ := Ideal.exists_minimalPrimes_le hI
    by_cases he : ∃ i, P = RingHom.ker (T.v i)
    · obtain ⟨i,rfl⟩ := he
      obtain ⟨r,hr,_⟩ := liftClosed _ (T.integral i) y ⊥ hP'
      exact ⟨r,i,hr⟩
    · have hm : P ∈ S := ⟨hP,not_exists.mp he⟩
      exact (hW (inf_le_left.trans ((iInf_le (fun Q : S => Q.val) ⟨P,hm⟩).trans hP'))).elim
  · intro L _ _ r i hr
    apply ho
    intro he
    exact hr (inf_le_right.trans ((T.memImage D _).mpr ⟨r,i,rfl,
      (Ideal.span_singleton_le_iff_mem _).mpr he⟩))

def enlarge (W : Ideal A) : Ideal A :=
  W ⊓ ⨅ i, T.ImageOf (W.map (T.v i))

omit [IsAlgClosed K] in
theorem memEnlarge {L : Type u} [Field L] [IsAlgClosed L] (W : Ideal A) (y : A →+* L) :
    T.enlarge W ≤ RingHom.ker y ↔ W ≤ RingHom.ker y ∨
      ∃ (r : T.C →+* L) (i l : T.ι), r.comp (T.v i) = y ∧
        W ≤ RingHom.ker (r.comp (T.v l)) := by
  rw [enlarge,(RingHom.ker_isPrime _).inf_le,unionClosed]
  apply or_congr_right
  constructor
  · rintro ⟨l,hl⟩
    obtain ⟨r,i,hr,hr'⟩ := (T.memImage _ _).mp hl
    exact ⟨r,i,l,hr,(Ideal.map_le_iff_le_comap (f := T.v l) (K := RingHom.ker r)).mp hr'⟩
  · rintro ⟨r,i,l,hr,hl⟩
    exact ⟨l,(T.memImage _ _).mpr ⟨r,i,hr,Ideal.map_le_iff_le_comap.mpr hl⟩⟩

/-- Include all tuples meeting the first boundary. Away from it any
two tuples with one vertex in common have the same set of vertices.
Consequently one enlargement suffices. -/
theorem boundary [IsNoetherianRing A] (hI : G.Stable I)
    (hg : ∀ y, G.Path x y → RingHom.ker y ∈ I.minimalPrimes) :
    ∃ J : Ideal A, I < J ∧ G.Stable J ∧
      (∀ {L : Type u} [Field L] [IsAlgClosed L] (y : A →+* L),
        I ≤ RingHom.ker y → ¬ J ≤ RingHom.ker y →
        ∃ (r : T.C →+* L) (i : T.ι), r.comp (T.v i) = y) ∧
      ∀ {L : Type u} [Field L] [IsAlgClosed L] (r : T.C →+* L) (i : T.ι),
        ¬ J ≤ RingHom.ker (r.comp (T.v i)) → T.Complete r := by
  obtain ⟨W,hW,hlift,hcomp⟩ := T.firstBoundary hg
  let J := I ⊔ T.enlarge W
  have hx := (hg x .refl).1.2
  have hlt : I < J := by
    refine lt_iff_le_not_ge.mpr ⟨le_sup_left,fun h => ?_⟩
    have hm : T.enlarge W ≤ RingHom.ker x := le_sup_right.trans (h.trans hx)
    rcases (T.memEnlarge W x).mp hm with h|⟨r,i,l,he,hr⟩
    · exact hW _ .refl h
    · have hp := T.related r i l
      rw [he] at hp
      exact hW _ hp hr
  have inside {L : Type u} [Field L] (r : T.C →+* L) (i : T.ι) :
      I ≤ RingHom.ker (r.comp (T.v i)) :=
    (T.contains hI hx i).trans (fun a ha => RingHom.mem_ker.mpr
      (by rw [RingHom.comp_apply,RingHom.mem_ker.mp ha,map_zero]))
  have outside {L : Type u} [Field L] [IsAlgClosed L] (y : A →+* L)
      (hy : I ≤ RingHom.ker y) (hj : ¬ J ≤ RingHom.ker y) :
      ¬ W ≤ RingHom.ker y :=
    fun h => hj (sup_le hy ((T.memEnlarge W y).mpr (.inl h)))
  refine ⟨J,hlt,?_,fun y hy h => hlift y hy (outside y hy h),
    fun r i h => hcomp r i (outside _ (inside r i) h)⟩
  intro L _ _ y z he hy
  have hIy : I ≤ RingHom.ker y := hlt.le.trans hy
  have hIz := hI he hIy
  by_contra hz
  have hz' := outside z hIz hz
  obtain ⟨r,i,rfl⟩ := hlift z hIz hz'
  have hgood := hcomp r i hz'
  obtain ⟨l,hl⟩ := (hgood.2 i y).mp (.single he.rev)
  have avoid (t : T.ι) : ¬ W ≤ RingHom.ker (r.comp (T.v t)) :=
    fun ht => hz (sup_le hIz ((T.memEnlarge _ _).mpr (.inr ⟨r,i,t,rfl,ht⟩)))
  have hy' : ¬ W ≤ RingHom.ker y := hl ▸ avoid l
  have hm : T.enlarge W ≤ RingHom.ker y := le_sup_right.trans hy
  obtain ⟨s,m,n,hs,hw⟩ := ((T.memEnlarge W _).mp hm).resolve_left hy'
  obtain ⟨t,ht⟩ := (hgood.2 i _).mp ((Relation.ReflTransGen.single he.rev).trans
    (show G.Path y (s.comp (T.v n)) from hs ▸ T.related s m n))
  exact avoid t (ht.symm ▸ hw)

end BCHM.BPF.Orbit.Graph.Tuple
end
