// openjml --esc AssumeExample2AnsWithMaintaining.java
public class AssumeExample2AnsWithMaintaining {
    public boolean isSortedIncreasing(int[] a) {
        //@ assume a != null; // implicit in JML
        // first assume here
        //@ assume 0 < a.length < Integer.MAX_VALUE-1;

        int i = 0;

        //@ maintaining 0 <= i <= a.length-1 < Integer.MAX_VALUE-1;
        //@ maintaining (\forall int k; 0 <= k < i; a[k] <= a[k+1]);
        //@ loop_assigns i;
        //@ decreasing a.length - 1 - i;
        while (i < a.length-1) {
            if (a[i] > a[i+1]) {
                //@ assert (\exists int k; 0 <= k < a.length-1; a[k] > a[k+1]);
                return false;
            }
            //@ assert 0 <= i < a.length-1 < Integer.MAX_VALUE-1;
            //@ assert (\forall int k; 0 <= k <= i; a[k] <= a[k+1]);
            i++;
            //@ assert 0 <= i <= a.length-1 < Integer.MAX_VALUE-1;
        }
        //@ assert i == a.length-1;
        //@ assert (\forall int k; 0 <= k < a.length-1; a[k] <= a[k+1]);
        return true;
    }
}
