// openjml --esc AssumeExample2Ans.java
public class AssumeExample2Ans {
    public boolean isSortedIncreasing(int[] a) {
        //@ assume a != null; // implicit in JML, so not needed
 
        if (a.length <= 1) {
            return true;
        }

        int i = 0;

        while (i < a.length-1) {
            // first assume below
            //@ assume 0 <= i;
            if (a[i] > a[i+1]) {
                //@ assert (\exists int k; 0 <= k < a.length-1; a[k] > a[k+1]);
                return false;
            }
 
            i = i+1;
        }
        // second assume (or several) below
        //@ assume i <= a.length-1;
        //@ assume (\forall int k; 0 <= k < i; a[k] <= a[k+1]);

        //@ assert (\forall int k; 0 <= k < a.length-1; a[k] <= a[k+1]);
        return true;
    }
}
