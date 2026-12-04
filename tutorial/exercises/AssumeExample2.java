// openjml --esc AssumeExample2.java
public class AssumeExample2 {
    public boolean isSortedIncreasing(int[] a) {
        //@ assume a != null; // implicit in JML
        // first assume here

        for (int i = 0; i < a.length-1; i++) {
            if (a[i] > a[i+1]) {
                //@ assert (\exists int k; 0 <= k < a.length-1; a[k] > a[k+1]);
                return false;
            }
        }
        //@ assert (\forall int k; 0 <= k < a.length-1; a[k] <= a[k+1]);
        return true;
    }
}
