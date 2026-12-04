// openjml --esc AssumeExample2Ans.java
public class AssumeExample2Ans {
    public boolean isSortedIncreasing(int[] a) {
        //@ assume a != null; // implicit in JML
        // first assume here
        //@ assume 0 < a.length < Integer.MAX_VALUE;

        if (a.length == 1) {
            return true;
        }

        //@ assert 1 < a.length < Integer.MAX_VALUE;

        int i = 0;

        // Without the two maintaining clauses below, this doesn't verify
        // but it does verify with them!
        // //@ maintaining 0 <= i <= a.length-1;
        // //@ maintaining (\forall int k; 0 <= k < i; a[k] <= a[k+1]);
        // The following two clauses don't seem to make any difference
        //@ decreasing a.length - 1 - i;
        //@ loop_assigns i;
        while (i < a.length-1) {
            //@ assume 0 <= i;
            //@ assert i < a.length - 1;
            //@ assert i < Integer.MAX_VALUE - 1;
            //@ assume 0 <= i < a.length - 1 < Integer.MAX_VALUE - 1;
            //@ assume (\forall int k; 0 <= k < i; a[k] <= a[k+1]);
            if (a[i] > a[i+1]) {
                //@ assert (\exists int k; 0 <= k < a.length-1; a[k] > a[k+1]);
                return false;
            }
            //@ assert 0 <= i < a.length-1 < Integer.MAX_VALUE-1;
            //@ assert (\forall int k; 0 <= k <= i; a[k] <= a[k+1]);
            i = i+1;
            //@ assert 0 <= i <= a.length-1 < Integer.MAX_VALUE-1;
        }
        //@ show i, a.length;
        //@ assert 0 <= i <= Integer.MAX_VALUE;
        //@ assert 0 <= a.length-1 <= Integer.MAX_VALUE;
        //@ assert i == a.length-1;
        //@ assert (\forall int k; 0 <= k < a.length-1; a[k] <= a[k+1]);
        return true;
    }
}
