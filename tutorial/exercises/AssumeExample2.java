// openjml --esc AssumeExample2.java
public class AssumeExample2 {
    public boolean isSortedNonDecreasing(int[] a) {
        //@ assume a != null; // implicit in JML, so not needed
 
        int i = 0;

        while (i < a.length-1) {
            // first assume below

            if (a[i] > a[i+1]) {
                //@ assert (\exists int k; 0 <= k < a.length-1; a[k] > a[k+1]);
                return false;
            }
 
            i = i+1;
         }
         // second assume (or several) below

         //@ assert (\forall int k; 0 <= k < a.length-1; a[k] <= a[k+1]);
        return true;
    }
}
