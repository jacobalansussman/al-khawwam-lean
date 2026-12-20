module
public import KhawwamBSD

public section
open OldestOpen.Khawwam.Abel

theorem smoke_answer26_3_8 :
    answer26 (3/8) (by norm_num) = true :=
  (answer26_correct (3/8) (by norm_num)).mpr ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num⟩

theorem smoke_answer27_1_4 :
    answer27 (1/4) (by norm_num) = true :=
  (answer27_correct (1/4) (by norm_num)).mpr ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num⟩

#check smoke_answer26_3_8
#check smoke_answer27_1_4
#print axioms smoke_answer26_3_8
#print axioms smoke_answer27_1_4
